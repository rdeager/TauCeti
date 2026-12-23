/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.DirectSum.Component
public import TauCeti.RingTheory.KoszulComplex.BaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct

/-!
# Strands of a graded Koszul complex

Let `A` be a commutative graded `R`-algebra with pieces `𝒜 i`, and let `ℓ : V → A` be an `R`-linear
map with values in `𝒜 e`. For a right-cancellative grading monoid, the Koszul complex `A ⊗ ⋀ V`
of `ℓ` is the direct sum of the strands

`⋯ → 𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 (i + e) ⊗ ⋀ᵃ V → 𝒜 (i + 2e) ⊗ ⋀ᵃ⁻¹ V → ⋯`.

The differential is defined for any grading monoid and every pair of degrees `i` and `j` as a
component of the differential of the whole complex. The results assume `i + e = j`. Right
cancellation ensures that projection onto each strand commutes with the differential, so
exactness passes to the strands.

## Main definitions

* `LinearMap.strandKoszulDifferential 𝒜 ℓ i j a`: the component
  `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` of the Koszul differential.

## Main results

* `LinearMap.rTensor_subtype_strandKoszulDifferential`: the inclusions of the pieces commute with
  the differentials.
* `LinearMap.strandKoszulDifferential_comp_strandKoszulDifferential`: a strand is a complex.
* `LinearMap.strandKoszulDifferential_map`: naturality in the algebra and the module.
* `LinearMap.exact_strandKoszulDifferential`: if the grading monoid is right-cancellative,
  exactness in positive degrees passes from the Koszul complex to its strands.
-/

public section

noncomputable section

open scoped TensorProduct
open TauCeti

namespace LinearMap

variable {R V A ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A]
  [DecidableEq ι]

section AddMonoid

variable [AddMonoid ι] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]

/-- The component `𝒜 i ⊗ ⋀ᵃ⁺¹ V → 𝒜 j ⊗ ⋀ᵃ V` of the Koszul differential of `ℓ : V → A`. If `ℓ` has
values in `𝒜 e` and `i + e = j`, it is the restriction of the differential. -/
def strandKoszulDifferential (ℓ : V →ₗ[R] A) (i j : ι) (a : ℕ) :
    𝒜 i ⊗[R] ⋀[R]^(a + 1) V →ₗ[R] 𝒜 j ⊗[R] ⋀[R]^a V :=
  (homogeneousProj 𝒜 j).rTensor _ ∘ₗ (ℓ.baseChangeKoszulDifferential a).restrictScalars R ∘ₗ
    (𝒜 i).subtype.rTensor _

variable {𝒜} {ℓ : V →ₗ[R] A} {e : ι}

/-- The differential of a strand on `s ⊗ v₀ ∧ ⋯ ∧ vₐ` is
`∑ₜ (-1) ^ t s ℓ(vₜ) ⊗ v₀ ∧ ⋯ ∧ v̂ₜ ∧ ⋯ ∧ vₐ`. -/
theorem strandKoszulDifferential_tmul_ιMulti (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι} (hij : i + e = j)
    (a : ℕ) (s : 𝒜 i) (v : Fin (a + 1) → V) :
    strandKoszulDifferential 𝒜 ℓ i j a (s ⊗ₜ exteriorPower.ιMulti R (a + 1) v) =
      ∑ t : Fin (a + 1), (-1 : ℤ) ^ (t : ℕ) •
        (⟨s * ℓ (v t), hij ▸ SetLike.mul_mem_graded s.property (hℓ (v t))⟩ : 𝒜 j) ⊗ₜ
          exteriorPower.ιMulti R a (t.removeNth v) := by
  have h (t : Fin (a + 1)) : (s * ℓ (v t) : A) ∈ 𝒜 j :=
    hij ▸ SetLike.mul_mem_graded s.property (hℓ (v t))
  simp [strandKoszulDifferential, baseChangeKoszulDifferential_tmul_ιMulti,
    homogeneousProj_apply_of_mem 𝒜 (h _), -homogeneousProj_apply]

/-- The inclusion of a strand in the Koszul complex commutes with the differentials. -/
theorem rTensor_subtype_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι}
    (hij : i + e = j) (a : ℕ) (x : 𝒜 i ⊗[R] ⋀[R]^(a + 1) V) :
    (𝒜 j).subtype.rTensor _ (strandKoszulDifferential 𝒜 ℓ i j a x) =
      ℓ.baseChangeKoszulDifferential a ((𝒜 i).subtype.rTensor _ x) := by
  induction x using TensorProduct.inductionOn_tmul_ιMulti with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s v =>
    simp [strandKoszulDifferential_tmul_ιMulti hℓ hij, baseChangeKoszulDifferential_tmul_ιMulti]

/-- The differentials of a strand compose to zero. -/
theorem strandKoszulDifferential_comp_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j l : ι}
    (hij : i + e = j) (hjl : j + e = l) (a : ℕ) :
    strandKoszulDifferential 𝒜 ℓ j l a ∘ₗ strandKoszulDifferential 𝒜 ℓ i j (a + 1) = 0 := by
  refine LinearMap.ext fun x ↦ DirectSum.subtype_rTensor_injective 𝒜 _ l ?_
  rw [comp_apply, rTensor_subtype_strandKoszulDifferential hℓ hjl,
    rTensor_subtype_strandKoszulDifferential hℓ hij,
    baseChangeKoszulDifferential_baseChangeKoszulDifferential, LinearMap.zero_apply, map_zero]

/-- **Naturality of the strands.** Let `α : A → B` be a map of graded algebras and `g : V → W` a
linear map with `α ∘ ℓ = ℓ' ∘ g`. The maps `α ⊗ ⋀ g` between the strands of `ℓ` and `ℓ'` commute
with the differentials. -/
theorem strandKoszulDifferential_map {W B : Type*} [AddCommGroup W] [Module R W] [CommRing B]
    [Algebra R B] {ℬ : ι → Submodule R B} [GradedAlgebra ℬ] {ℓ' : W →ₗ[R] B} {α : A →ₐ[R] B}
    {g : V →ₗ[R] W} (h : α.toLinearMap ∘ₗ ℓ = ℓ' ∘ₗ g) (hα : ∀ i, ∀ x ∈ 𝒜 i, α.toLinearMap x ∈ ℬ i)
    (hℓ : ∀ v, ℓ v ∈ 𝒜 e) (hℓ' : ∀ w, ℓ' w ∈ ℬ e) {i j : ι} (hij : i + e = j) (a : ℕ)
    (x : 𝒜 i ⊗[R] ⋀[R]^(a + 1) V) :
    strandKoszulDifferential ℬ ℓ' i j a
        (TensorProduct.map (α.toLinearMap.restrict (hα i)) (exteriorPower.map (a + 1) g) x) =
      TensorProduct.map (α.toLinearMap.restrict (hα j)) (exteriorPower.map a g)
        (strandKoszulDifferential 𝒜 ℓ i j a x) := by
  have hι (l : ι) (b : ℕ) (y : 𝒜 l ⊗[R] ⋀[R]^b V) :
      (ℬ l).subtype.rTensor _
          (TensorProduct.map (α.toLinearMap.restrict (hα l)) (exteriorPower.map b g) y) =
        TensorProduct.map α.toLinearMap (exteriorPower.map b g) ((𝒜 l).subtype.rTensor _ y) := by
    rw [← comp_apply, ← comp_apply, rTensor_comp_map, map_comp_rTensor, subtype_comp_restrict,
      domRestrict]
  apply DirectSum.subtype_rTensor_injective ℬ _ j
  rw [rTensor_subtype_strandKoszulDifferential hℓ' hij, hι, hι,
    rTensor_subtype_strandKoszulDifferential hℓ hij, baseChangeKoszulDifferential_map h]

end AddMonoid

variable [AddRightCancelMonoid ι] {𝒜 : ι → Submodule R A} [GradedAlgebra 𝒜] {ℓ : V →ₗ[R] A} {e : ι}

/-- The projection of the Koszul complex onto a strand commutes with the differentials. -/
theorem strandKoszulDifferential_rTensor_homogeneousProj (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j : ι}
    (hij : i + e = j) (a : ℕ) (x : A ⊗[R] ⋀[R]^(a + 1) V) :
    strandKoszulDifferential 𝒜 ℓ i j a ((homogeneousProj 𝒜 i).rTensor _ x) =
      (homogeneousProj 𝒜 j).rTensor _ (ℓ.baseChangeKoszulDifferential a x) := by
  have hp (l : ι) : (𝒜 l).subtype ∘ₗ homogeneousProj 𝒜 l = GradedAlgebra.proj 𝒜 l := by
    ext
    simp
  apply DirectSum.subtype_rTensor_injective 𝒜 _ j
  rw [rTensor_subtype_strandKoszulDifferential hℓ hij, ← rTensor_comp_apply, ← rTensor_comp_apply,
    hp, hp, ← hij, rTensor_proj_baseChangeKoszulDifferential ℓ hℓ]

/-- **Exactness of the strands.** For a right-cancellative grading monoid, exactness of the
Koszul complex of `ℓ` in degree `a + 1` implies exactness of each strand in that degree. -/
theorem exact_strandKoszulDifferential (hℓ : ∀ v, ℓ v ∈ 𝒜 e) {i j l : ι} (hij : i + e = j)
    (hjl : j + e = l) {a : ℕ}
    (hex : Function.Exact (ℓ.baseChangeKoszulDifferential (a + 1))
      (ℓ.baseChangeKoszulDifferential a)) :
    Function.Exact (strandKoszulDifferential 𝒜 ℓ i j (a + 1))
      (strandKoszulDifferential 𝒜 ℓ j l a) := by
  refine exact_of_comp_of_mem_range
    (strandKoszulDifferential_comp_strandKoszulDifferential hℓ hij hjl a) fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := (hex ((𝒜 j).subtype.rTensor _ x)).1 (by
    rw [← rTensor_subtype_strandKoszulDifferential hℓ hjl, hx, map_zero])
  refine ⟨(homogeneousProj 𝒜 i).rTensor _ y, ?_⟩
  rw [strandKoszulDifferential_rTensor_homogeneousProj hℓ hij, hy, ← rTensor_comp_apply,
    homogeneousProj_comp_subtype, rTensor_id, id_apply]

end LinearMap
