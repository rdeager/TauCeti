/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.Algebra.Category.GradedModuleCat.Reduction
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Module.GradedModule.Nakayama.Basic
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.CategoryTheory.EpiMono

/-!
# Minimal complexes of graded modules

Let `A` be a `ℤ`-graded algebra. A complex of graded `A`-modules, of any shape, is minimal if its
differentials take values in `A₊ M`, the products of scalars of positive degree with elements of
the target `M`. No finiteness, projectivity or boundedness is part of the definition.

A homotopy equivalence between minimal complexes whose terms are bounded below in internal degree
is an isomorphism. Graded minimality differs from minimality for the Jacobson radical. Over the
polynomial ring `k[x]` over a field, multiplication by `x` gives a graded minimal complex
`k[x](−1) ⟶ k[x]`, although the Jacobson radical is zero.

A term of a minimal complex vanishes if it is bounded below in internal degree, the complex is
exact there and the outgoing differential vanishes. Suppose each term of a minimal chain complex is
bounded below in internal degree and the complex vanishes in sufficiently negative degrees.
If the homology vanishes in negative degrees, then the terms do too.

## Main results

* `HomologicalComplex.IsGradedMinimal`: minimal complexes of graded modules.
* `HomologicalComplex.isGradedMinimal_iff_positiveReduction_eq_zero`: minimality means that the
  differentials vanish modulo `A₊`.
* `HomologicalComplex.IsGradedMinimal.mapHomologicalComplex_extendScalars_d_eq_zero`: extending
  scalars along a graded map `A → B` that kills `A₊` gives a complex with zero differentials.
* `HomologicalComplex.IsGradedMinimal.isIso_hom_of_homotopyEquiv`: uniqueness of minimal
  complexes.
* `HomologicalComplex.IsGradedMinimal.isZero_X_of_exactAt` and
  `HomologicalComplex.IsGradedMinimal.isZero_X_of_forall_lt_exactAt`: vanishing of terms.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Proposition (5.2.5), over a field.
-/

public section

open CategoryTheory Limits TauCeti TauCeti.GradedModuleCat

universe v uk uA uB

namespace HomologicalComplex

section Ring

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {ι : Type*} {c : ComplexShape ι} {K L : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- A complex of graded modules is minimal if every differential takes values in `A₊` times its
target. Gradings are by `ℤ`. A multigraded complex is regarded as graded by total degree here, so
`A₊` is spanned by the elements of positive total degree. -/
def IsGradedMinimal (K : HomologicalComplex (GradedModuleCat.{v} 𝒜) c) : Prop :=
  ∀ i j, ∀ x : K.X i, (K.d i j).hom x ∈ (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k (K.X j))

/-- Minimality, unfolded: every differential takes values in `A₊` times its target. -/
theorem isGradedMinimal_iff : K.IsGradedMinimal ↔ ∀ i j, ∀ x : K.X i,
    (K.d i j).hom x ∈ (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k (K.X j)) :=
  Iff.rfl

/-- A complex with zero differentials is minimal. -/
theorem isGradedMinimal_of_d_eq_zero (h : ∀ i j, K.d i j = 0) : K.IsGradedMinimal :=
  isGradedMinimal_iff.mpr fun i j _ ↦ by simp [h]

/-- Minimality can be checked on the differentials allowed by the complex shape. -/
theorem isGradedMinimal_iff_forall_rel : K.IsGradedMinimal ↔ ∀ i j, c.Rel i j → ∀ x : K.X i,
    (K.d i j).hom x ∈ (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k (K.X j)) := by
  refine ⟨fun h i j _ ↦ h i j, fun h i j ↦ ?_⟩
  by_cases hij : c.Rel i j
  · exact h i j hij
  · simp [K.shape i j hij]

/-- A complex is minimal if and only if its differentials vanish modulo `A₊`. -/
theorem isGradedMinimal_iff_positiveReduction_eq_zero :
    K.IsGradedMinimal ↔ ∀ i j, positiveReduction (K.d i j) = 0 := by
  refine forall₂_congr fun i j ↦ ⟨fun h ↦ ?_, fun h x ↦ ?_⟩
  · ext x
    simpa using h x
  · simpa using LinearMap.congr_fun h (Submodule.Quotient.mk x)

namespace IsGradedMinimal

/-- Minimality is preserved by isomorphisms of complexes. -/
theorem of_iso (hK : K.IsGradedMinimal) (e : K ≅ L) : L.IsGradedMinimal := by
  rw [isGradedMinimal_iff_positiveReduction_eq_zero] at hK ⊢
  intro i j
  have h : L.d i j = e.inv.f i ≫ K.d i j ≫ e.hom.f j := by
    rw [← e.hom.comm, ← comp_f_assoc, e.inv_hom_id, id_f, Category.id_comp]
  rw [h, positiveReduction_comp, positiveReduction_comp, hK, LinearMap.comp_zero,
    LinearMap.zero_comp]

/-- Homotopic maps between minimal complexes agree modulo `A₊`. -/
theorem sub_mem_of_homotopy (hK : K.IsGradedMinimal) (hL : L.IsGradedMinimal) {f g : K ⟶ L}
    (h : Homotopy f g) (i : ι) (x : K.X i) :
    (f.f i).hom x - (g.f i).hom x ∈
      (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k (L.X i)) := by
  have he := congrArg (fun a : K.X i ⟶ L.X i ↦ a.hom x) (h.comm i)
  simp only [dNext, prevD, AddMonoidHom.mk'_apply, hom_add, GradedModuleCat.hom_comp,
    LinearMap.add_apply, LinearMap.comp_apply] at he
  rw [he, add_sub_cancel_right]
  exact add_mem (Submodule.map_mem_smul_top _ (h.hom (c.next i) i).hom (hK i (c.next i) x))
    (hL (c.prev i) i ((h.hom i (c.prev i)).hom x))

/-- A self-map homotopic to the identity on a minimal complex with terms bounded below is an
isomorphism. -/
theorem isIso_of_homotopy_id (hK : K.IsGradedMinimal)
    (hb : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥) {f : K ⟶ K}
    (h : Homotopy f (𝟙 K)) : IsIso f := by
  -- As for `HomologicalComplex.IsMinimal`, apply Nakayama to each component, here in the
  -- graded form using the lower bound instead of the Jacobson radical.
  have (i : ι) : IsIso (f.f i) := by
    obtain ⟨b, hb⟩ := hb i
    exact isIso_of_sub_id_mem_positive_smul_top hb fun x ↦ by
      simpa using hK.sub_mem_of_homotopy hK h i x
  exact Hom.isIso_of_components f

/-- **Uniqueness of minimal complexes.** A homotopy equivalence between minimal complexes of graded
modules with terms bounded below is an isomorphism of complexes. -/
theorem isIso_hom_of_homotopyEquiv (hK : K.IsGradedMinimal) (hL : L.IsGradedMinimal)
    (hbK : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥)
    (hbL : ∀ i, ∃ b : ℤ, ∀ p < b, (L.X i).grading.piece p = ⊥)
    (e : HomotopyEquiv K L) : IsIso e.hom :=
  IsIso.of_isIso_comp_of_isIso_comp (hL.isIso_of_homotopy_id hbL e.homotopyInvHomId)
    (hK.isIso_of_homotopy_id hbK e.homotopyHomInvId)

/-- A term of a minimal complex that is bounded below in internal degree vanishes if the complex is
exact there and the outgoing differential vanishes. -/
theorem isZero_X_of_exactAt (hK : K.IsGradedMinimal) {i : ι} {b : ℤ}
    (hb : ∀ p < b, (K.X i).grading.piece p = ⊥) (hi : K.ExactAt i)
    (hnext : K.d i (c.next i) = 0) : IsZero (K.X i) := by
  have hepi : Epi (K.d (c.prev i) i) := (K.sc i).exact_iff_epi hnext |>.mp hi
  have : Subsingleton (K.X i) := by
    refine InternalGrading.subsingleton_of_positive_smul_top_eq_top 𝒜 b hb
      ((Submodule.eq_top_iff').mpr fun y ↦ ?_)
    obtain ⟨x, rfl⟩ := (GradedModuleCat.epi_iff_surjective _).mp hepi y
    exact hK _ _ x
  exact isZero_of_subsingleton _

end IsGradedMinimal

end Ring

section ExtendScalars

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  {ι : Type*} {c : ComplexShape ι} {K : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- Extending the scalars of a minimal complex along a graded map `A → B` that kills the elements
of positive degree gives a complex with zero differentials. For an augmentation `A → k` this is the
complex `K ⊗[A] k`. -/
theorem IsGradedMinimal.mapHomologicalComplex_extendScalars_d_eq_zero (hK : K.IsGradedMinimal)
    (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
    (hpos : ∀ i > 0, ∀ a ∈ 𝒜 i, algebraMap A B a = 0) (i j : ι) :
    (((extendScalars hf).mapHomologicalComplex c).obj K).d i j = 0 := by
  have h (y : K.X j) (hy : y ∈ (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k (K.X j))) :
      (1 : B) ⊗ₜ[A] y = 0 := by
    induction hy using Submodule.smul_induction_on' with
    | smul a ha y _ =>
      have ha' : algebraMap A B a = 0 := by
        have : (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) ≤
            LinearMap.ker (IsScalarTower.toAlgHom k A B).toLinearMap :=
          iSup₂_le hpos
        exact this ha
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, ha', zero_mul, TensorProduct.zero_tmul]
    | add y _ z _ hy hz => rw [TensorProduct.tmul_add, hy, hz, add_zero]
  refine extendScalars_hom_ext hf _ fun x ↦ ?_
  rw [Functor.mapHomologicalComplex_obj_d, extendScalars_map_tmul, h _ (hK i j x),
    hom_zero, LinearMap.zero_apply]

end ExtendScalars

end HomologicalComplex

/-- A minimal chain complex of graded modules bounded below in internal degree whose terms vanish in
all sufficiently negative degrees, and which is exact in all degrees `< n`, has no terms in degrees
`< n`. -/
theorem HomologicalComplex.IsGradedMinimal.isZero_X_of_forall_lt_exactAt
    {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
    {K : ChainComplex (GradedModuleCat.{v} 𝒜) ℤ} (hK : K.IsGradedMinimal)
    (hb : ∀ i, ∃ b : ℤ, ∀ p < b, (K.X i).grading.piece p = ⊥)
    {m : ℤ} (hm : ∀ i < m, IsZero (K.X i)) {n : ℤ} (hn : ∀ i < n, K.ExactAt i)
    {i : ℤ} (hi : i < n) : IsZero (K.X i) := by
  by_cases him : i < m
  · exact hm i him
  induction i, not_lt.mp him using Int.leInduction with
  | base =>
    obtain ⟨b, hb⟩ := hb m
    exact hK.isZero_X_of_exactAt hb (hn m hi) ((hm _ (by simp)).eq_of_tgt _ _)
  | succ i him' ih =>
    obtain ⟨b, hb⟩ := hb (i + 1)
    refine hK.isZero_X_of_exactAt hb (hn _ hi) ?_
    exact ((show IsZero (K.X ((ComplexShape.down ℤ).next (i + 1))) by
      rw [ChainComplex.next, add_sub_cancel_right]
      exact ih (by omega) (by omega))).eq_of_tgt _ _
