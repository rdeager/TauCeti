/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.Minimal.Basic
public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential
public import TauCeti.Algebra.Homology.TotalComplex.ColumnResolution
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import TauCeti.Algebra.Homology.HomologicalComplex.Projective.ZeroDifferential
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Minimal complexes assembled from extended graded modules

Let `A → B` be a graded algebra map, with `A` commutative and `B` zero in negative degrees. A
graded map `B ⊗[A] P ⟶ B ⊗[A] P'` takes values in `B₊ (B ⊗[A] P')` if `P` and `P'` have no common
degree. So a block triangular complex is minimal if its diagonal blocks have zero differential and
its pieces are extended from graded modules in pairwise disjoint degrees.

Together with the assembly of towers in the derived category, this gives minimal complexes. Suppose
that an object of the derived category of graded `B`-modules has a finite tower whose `p`-th piece
is a complex with zero differential and terms `B ⊗[A] P p n`, with `P p n` projective over `A`. If
the modules `P p n` and `P q m` have no common degree for `q < p`, the object is
represented by a minimal complex with terms `⨁ p, B ⊗[A] P p n`. The main case is `A = B₀`, with
`P p n` concentrated in degree `p`. Then `B ⊗[A] P p n` is a direct summand of a direct sum of
copies of `B` generated in degree `p`.

## Main results

* `HomologicalComplex.TriangularDecomposition.isGradedMinimal`: minimality is checked on blocks.
* `TauCeti.GradedModuleCat.exists_isGradedMinimal_of_tower`: assembly of a minimal complex.
* `TauCeti.GradedModuleCat.exists_isGradedMinimal_total`: the minimal complex of a double complex
  whose columns are resolved by extended modules.

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Theorem 5.5 and its proof.
-/

public section

noncomputable section

open CategoryTheory Limits Pretriangulated TauCeti TauCeti.GradedModuleCat
open scoped TensorProduct

universe v uk uA uB w

namespace HomologicalComplex.TriangularDecomposition

variable {k : Type uk} [CommRing k] {A : Type uA} [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  {ι J : Type*} {c : ComplexShape ι} [Fintype J] [LinearOrder J]
  {F : HomologicalComplex (GradedModuleCat.{v} 𝒜) c}
  {G : J → HomologicalComplex (GradedModuleCat.{v} 𝒜) c}

/-- A complex with a triangular decomposition is minimal if its pieces are minimal and its blocks
below the diagonal take values in `A₊` times their targets. -/
theorem isGradedMinimal (D : TriangularDecomposition F G) (hG : ∀ p, (G p).IsGradedMinimal)
    (h : ∀ p q, q < p → ∀ i j (x : (G p).X i), (D.inc p i ≫ F.d i j ≫ D.proj q j).hom x ∈
      (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k ((G q).X j))) :
    F.IsGradedMinimal := by
  refine isGradedMinimal_iff.mpr fun i j x ↦ ?_
  have hblock (p q : J) (y : (G p).X i) : (D.inc p i ≫ F.d i j ≫ D.proj q j).hom y ∈
      (⨆ (m : ℤ) (_ : 0 < m), 𝒜 m) • (⊤ : Submodule k ((G q).X j)) := by
    obtain hpq | rfl | hpq := lt_trichotomy p q
    · simp [D.inc_d_proj_of_lt hpq]
    · simpa using isGradedMinimal_iff.mp (hG p) i j y
    · exact h p q hpq i j y
  have hd : F.d i j = ∑ p, ∑ q, D.proj p i ≫ (D.inc p i ≫ F.d i j ≫ D.proj q j) ≫ D.inc q j := by
    have := congr($(D.sum_proj_inc i) ≫ F.d i j ≫ $(D.sum_proj_inc j))
    rw [Finset.sum_comm]
    simpa [Preadditive.sum_comp, Preadditive.comp_sum] using this.symm
  let ev : (F.X i ⟶ F.X j) →+ F.X j :=
    { toFun := fun f ↦ f.hom x, map_zero' := by simp, map_add' := by simp }
  have hx : (F.d i j).hom x = ∑ p, ∑ q, (D.inc q j).hom
      ((D.inc p i ≫ F.d i j ≫ D.proj q j).hom ((D.proj p i).hom x)) := by
    simpa [ev, map_sum] using congr(ev $hd)
  rw [hx]
  exact sum_mem fun p _ ↦ sum_mem fun q _ ↦
    Submodule.map_mem_smul_top _ (D.inc q j).hom (hblock p q _)

end HomologicalComplex.TriangularDecomposition

namespace TauCeti.GradedModuleCat

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [Ring B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ]
  (hf : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)

/-- **Assembly of a minimal complex.** Let `B` vanish in negative degrees, and let `Y r` be the end
of a finite tower in the derived category of graded `B`-modules, starting from zero, whose `p`-th
piece has zero differential and terms `B ⊗[A] P p n`. Suppose that the `P p n` are projective over
`A` and have no degree in common with the `P q m` for `q < p`. Then `Y r` is represented by a
minimal complex with terms `⨁ p, B ⊗[A] P p n` and block triangular differential. -/
theorem exists_isGradedMinimal_of_tower [HasDerivedCategory.{w} (GradedModuleCat.{max uB v} ℬ)]
    (hℬ : ∀ i < 0, ℬ i = ⊥) {r : ℕ}
    (Y : Fin (r + 1) → DerivedCategory (GradedModuleCat.{max uB v} ℬ))
    (hY : IsZero (Y 0)) (P : Fin r → ℤ → GradedModuleCat.{v} 𝒜)
    [∀ p n, Module.Projective A (P p n)]
    (hP : ∀ p q, q < p → ∀ m n d, (P p m).grading.piece d = ⊥ ∨ (P q n).grading.piece d = ⊥)
    (f : ∀ p, Y p.castSucc ⟶ Y p.succ)
    (g : ∀ p, Y p.succ ⟶ DerivedCategory.Q.obj
      (HomologicalComplex.graded (.up ℤ) fun n ↦ (extendScalars hf).obj (P p n)))
    (h : ∀ p, DerivedCategory.Q.obj
      (HomologicalComplex.graded (.up ℤ) fun n ↦ (extendScalars hf).obj (P p n)) ⟶
        (Y p.castSucc)⟦(1 : ℤ)⟧)
    (hT : ∀ p, Triangle.mk (f p) (g p) (h p) ∈ distTriang _) :
    ∃ F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ, F.IsGradedMinimal ∧
      Nonempty (F.TriangularDecomposition fun p ↦
        HomologicalComplex.graded (.up ℤ) fun n ↦ (extendScalars hf).obj (P p n)) ∧
      Nonempty (DerivedCategory.Q.obj F ≅ Y (Fin.last r)) := by
  have (p : Fin r) (n : ℤ) := projective_extendScalars_obj hf (P p n)
  obtain ⟨F, ⟨D⟩, e⟩ :=
    DerivedCategory.exists_triangularDecomposition_of_tower Y hY _ f g h hT
  refine ⟨F, D.isGradedMinimal (fun p ↦ ?_) fun p q hpq i j x ↦ ?_, ⟨D⟩, e⟩
  · exact HomologicalComplex.isGradedMinimal_of_d_eq_zero fun i j ↦ by simp
  · exact extendScalars_hom_apply_mem_positive_smul_top hf hℬ (hP p q hpq i j) _ x

/-- **A minimal complex from the columns of a double complex.** Let `B` vanish in negative degrees,
and let `K` be a double complex of graded `B`-modules whose columns vanish outside the positions
`-p` for `0 ≤ p < r`. Suppose that the column in position `-p` receives a quasi-isomorphism from a
complex with zero differential and terms `B ⊗[A] P p n`. Suppose also that the `P p n` are
projective over `A` and have no degree in common with the `P q m` for `q < p`. Then the total
complex of `K` is isomorphic in the derived category to a minimal complex with terms
`⨁ p, B ⊗[A] P p (n + p)` and block triangular differential. For `p = q + 1` the block from the
`p`-th to the `q`-th piece is the map induced by the horizontal differential
`K.X (-p) ⟶ K.X (-q)` on cohomology. -/
theorem exists_isGradedMinimal_total [HasDerivedCategory.{w} (GradedModuleCat.{max uB v} ℬ)]
    (hℬ : ∀ i < 0, ℬ i = ⊥) {r : ℕ}
    (K : HomologicalComplex₂ (GradedModuleCat.{max uB v} ℬ) (.up ℤ) (.up ℤ)) [K.HasTotal (.up ℤ)]
    (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p)) (P : Fin r → ℤ → GradedModuleCat.{v} 𝒜)
    [∀ p n, Module.Projective A (P p n)]
    (hP : ∀ p q, q < p → ∀ m n d, (P p m).grading.piece d = ⊥ ∨ (P q n).grading.piece d = ⊥)
    (s : ∀ p : Fin r, HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P p n)) ⟶
      K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex (GradedModuleCat.{max uB v} ℬ) ℤ)
      (T : F.TriangularDecomposition fun p : Fin r ↦ (HomologicalComplex.graded (.up ℤ)
        fun n ↦ (extendScalars hf).obj (P p n))⟦((p : ℕ) : ℤ)⟧),
      F.IsGradedMinimal ∧
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj (K.total (.up ℤ))) ∧
      ∀ (p q : Fin r) (h : (p : ℕ) = q + 1),
        ∃ φ : HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P p n)) ⟶
            HomologicalComplex.graded (.up ℤ) (fun n ↦ (extendScalars hf).obj (P q n)),
          (∀ m, HomologicalComplex.homologyMap φ m ≫ HomologicalComplex.homologyMap (s q) m =
            HomologicalComplex.homologyMap (s p) m ≫ HomologicalComplex.homologyMap
              (K.d (-((p : ℕ) : ℤ)) (-((q : ℕ) : ℤ))) m) ∧
          ∀ n, T.inc p n ≫ F.d n (n + 1) ≫ T.proj q (n + 1) = φ.f (n + ((p : ℕ) : ℤ)) ≫
            (HomologicalComplex.XIsoOfEq _ (by lia)).hom := by
  have (p : Fin r) (n : ℤ) := projective_extendScalars_obj hf (P p n)
  obtain ⟨F, T, e, hT⟩ := K.exists_triangularDecomposition_total hK _ s
  refine ⟨F, T, T.isGradedMinimal (fun p ↦ ?_) fun p q hpq i j x ↦ ?_, e, fun p q h ↦ ?_⟩
  · exact HomologicalComplex.isGradedMinimal_of_d_eq_zero fun i j ↦ by simp
  · exact extendScalars_hom_apply_mem_positive_smul_top hf hℬ (hP p q hpq _ _) _ x
  · obtain ⟨φ, hφ, hφ'⟩ := hT p q h
    refine ⟨φ, fun m ↦ ?_, hφ'⟩
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← cancel_epi ((DerivedCategory.homologyFunctorFactors _ m).hom.app _),
      ← DerivedCategory.homologyFunctorFactors_hom_naturality,
      ← DerivedCategory.homologyFunctorFactors_hom_naturality, hφ]

end TauCeti.GradedModuleCat
