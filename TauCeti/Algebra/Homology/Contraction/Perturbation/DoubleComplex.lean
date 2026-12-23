/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.Contraction.Perturbation
import Mathlib.Tactic.NoncommRing

/-!
# Transfer of a double complex to the homology of its columns

Let `M` be the total module of a double complex with anticommuting differentials `dᵥ`, which
preserves the columns `ℳ p`, and `dₕ`, which maps `ℳ p` to `ℳ (p - 1)`. Let `(i, p, h)` be a special
contraction of `(M, dᵥ)` onto `(N, 0)` whose homotopy preserves the columns. For instance, `N` is
the homology of the columns. If only finitely many columns are nonzero, the basic perturbation lemma
gives a special contraction of the total complex `(M, dᵥ + dₕ)` onto `N` with the differential

`∑ₗ (-1)ˡ p dₕ (h dₕ)ˡ i`,

a finite sum. The term with index `l` lowers the column by `l + 1`. In particular the term with
`l = 0` is the map `p dₕ i` induced by `dₕ` on the homology of the columns.

The signs depend on the convention `1 - i p = dᵥ h + h dᵥ` for contractions. With `h` replaced by
`-h` they all become `+`.

## Main definitions

* `TauCeti.LinearSpecialContraction.doubleComplexDifferential c dₕ r`: the sum of the terms with
  index `l < r`.
* `TauCeti.LinearSpecialContraction.perturbDoubleComplex`: the contraction of the total complex.

## Main results

* `TauCeti.LinearSpecialContraction.mul_homotopy_pow_eq_zero_of_columns`: the series is finite.
* `TauCeti.LinearSpecialContraction.mul_homotopy_mul_pow_mem_column`: the terms of the series
  lower the column.
* `TauCeti.LinearSpecialContraction.isHomogeneous_doubleComplexDifferential`: the transferred
  differential preserves the degree of the horizontal differential.
* `TauCeti.LinearSpecialContraction.range_doubleComplexDifferential_le`: if `dₕ` has values in
  `J M` for an ideal `J`, the transferred differential has values in `J N`.

## References

* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Theorem (5.5.1) of Eisenbud and Schreyer and Corollary (5.5.2). The total differential
  there is `dᵥ ± dₕ`, and the sum is written without signs.
* M. Crainic, *On the perturbation lemma, and deformations*, arXiv:math/0403266v1, §§2.3(iii),
  2.4 and 3.2, with the opposite sign for the homotopy.
-/

public section

noncomputable section

namespace TauCeti.LinearSpecialContraction

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dᵥ dₕ : Module.End R M} (c : LinearSpecialContraction dᵥ (0 : Module.End R N))

/-- The sum `∑ₗ (-1)ˡ p dₕ (h dₕ)ˡ i` over `l < r`, for a special contraction `(i, p, h)`. -/
def doubleComplexDifferential (dₕ : Module.End R M) (r : ℕ) : Module.End R N :=
  ∑ l ∈ Finset.range r, (-1 : ℤ) ^ l • (c.proj ∘ₗ (dₕ * (c.homotopy * dₕ) ^ l) ∘ₗ c.incl)

/-- The transferred differential is `∑ₗ (-1)ˡ p dₕ (h dₕ)ˡ i`. -/
theorem doubleComplexDifferential_def (r : ℕ) : c.doubleComplexDifferential dₕ r =
    ∑ l ∈ Finset.range r, (-1 : ℤ) ^ l • (c.proj ∘ₗ (dₕ * (c.homotopy * dₕ) ^ l) ∘ₗ c.incl) :=
  (rfl)

/-- If `(dₕ h)ʳ = 0`, the differential given by the basic perturbation lemma is the finite sum
`∑ₗ (-1)ˡ p dₕ (h dₕ)ˡ i` over `l < r`. -/
theorem perturbedDifferential_eq_doubleComplexDifferential {r : ℕ}
    (hr : (dₕ * c.homotopy) ^ r = 0) :
    c.perturbedDifferential dₕ = c.doubleComplexDifferential dₕ r := by
  have hU : IsUnit (1 + dₕ * c.homotopy) := IsNilpotent.isUnit_one_add ⟨r, hr⟩
  ext y
  rw [perturbedDifferential_def, zero_add, LinearMap.comp_apply, LinearMap.comp_apply,
    c.perturbationSeries_apply_eq_sum_of_pow_apply_eq_zero dₕ hU (k := r) (by simp [hr]), map_sum,
    doubleComplexDifferential, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h : (dₕ * c.homotopy) ^ l * dₕ = dₕ * (c.homotopy * dₕ) ^ l := mul_pow_mul ..
  obtain hl | hl := l.even_or_odd <;>
    simp [hl.neg_pow, ← h]

section Columns

variable {ℳ : ℤ → Submodule R M} (hh : ∀ p, ∀ x ∈ ℳ p, c.homotopy x ∈ ℳ p)
  (hdₕ : ∀ p, ∀ x ∈ ℳ p, dₕ x ∈ ℳ (p - 1))
include hh hdₕ

/-- The composite of the column homotopy followed by the horizontal differential lowers
the column by one. -/
theorem isHomogeneous_mul_homotopy :
    LinearMap.IsHomogeneous (dₕ * c.homotopy) ℳ ℳ (-1) :=
  LinearMap.isHomogeneous_def.mpr fun p x hx ↦ hdₕ p _ (hh p x hx)

/-- The operator `dₕ (h dₕ)ˡ` lowers the column by `l + 1`. -/
theorem mul_homotopy_mul_pow_mem_column (l : ℕ) {p : ℤ} {x : M} (hx : x ∈ ℳ p) :
    (dₕ * (c.homotopy * dₕ) ^ l) x ∈ ℳ (p - (l + 1)) := by
  rw [← mul_pow_mul]
  have hm := ((c.isHomogeneous_mul_homotopy hh hdₕ).pow l).map_mem (hdₕ p x hx)
  rw [show p - (l + 1) = p - 1 + l • (-1 : ℤ) by simp; ring]
  exact hm

/-- If the columns vanish outside `0 ≤ p < r`, then `(dₕ h)ʳ = 0`. -/
theorem mul_homotopy_pow_eq_zero_of_columns {r : ℕ} (htop : ⨆ p, ℳ p = ⊤)
    (hbot : ∀ p : ℤ, p < 0 ∨ r ≤ p → ℳ p = ⊥) : (dₕ * c.homotopy) ^ r = 0 := by
  have hr := (c.isHomogeneous_mul_homotopy hh hdₕ).pow r
  refine LinearMap.ker_eq_top.1 (top_le_iff.1 (htop ▸ iSup_le fun p x hx ↦ ?_))
  obtain hp | hp := lt_or_ge p (r : ℤ)
  · exact hr.apply_eq_zero_of_eq_bot (hbot _ (.inl (by simp; lia))) hx
  · obtain rfl : x = 0 := by simpa [hbot p (.inr hp)] using hx
    exact zero_mem _

/-- **Transfer of a double complex to its columns.** Let `dᵥ` and `dₕ` be anticommuting
differentials, and suppose that the columns vanish outside `0 ≤ p < r`. A special contraction
`(i, p, h)` of `(M, dᵥ)` onto `(N, 0)` whose homotopy preserves the columns gives a special
contraction of the total complex `(M, dᵥ + dₕ)` onto `N` with the differential
`∑ₗ (-1)ˡ p dₕ (h dₕ)ˡ i`. -/
def perturbDoubleComplex {r : ℕ} (htop : ⨆ p, ℳ p = ⊤) (hbot : ∀ p : ℤ, p < 0 ∨ r ≤ p → ℳ p = ⊥)
    (hsq : dₕ * dₕ = 0) (hanti : dᵥ * dₕ + dₕ * dᵥ = 0) :
    LinearSpecialContraction (dᵥ + dₕ) (c.doubleComplexDifferential dₕ r) :=
  have hr := c.mul_homotopy_pow_eq_zero_of_columns hh hdₕ htop hbot
  have hδ : (dᵥ + dₕ) ∘ₗ (dᵥ + dₕ) = dᵥ ∘ₗ dᵥ := by
    simp only [← Module.End.mul_eq_comp]
    rw [add_mul, mul_add, mul_add, hsq, add_zero, add_assoc, hanti, add_zero]
  (c.perturb dₕ hδ (IsNilpotent.isUnit_one_add ⟨r, hr⟩)).copy _ _ _ rfl
    (c.perturbedDifferential_eq_doubleComplexDifferential hr) rfl rfl rfl

variable {r : ℕ} (htop : ⨆ p, ℳ p = ⊤) (hbot : ∀ p : ℤ, p < 0 ∨ r ≤ p → ℳ p = ⊥)
  (hsq : dₕ * dₕ = 0) (hanti : dᵥ * dₕ + dₕ * dᵥ = 0)

/-- The inclusion after transfer to the total differential. -/
@[simp]
theorem perturbDoubleComplex_incl :
    (c.perturbDoubleComplex hh hdₕ htop hbot hsq hanti).incl =
      c.incl - c.homotopy ∘ₗ c.perturbationSeries dₕ ∘ₗ c.incl := by
  simp [perturbDoubleComplex]

/-- The projection after transfer to the total differential. -/
@[simp]
theorem perturbDoubleComplex_proj :
    (c.perturbDoubleComplex hh hdₕ htop hbot hsq hanti).proj =
      c.proj - c.proj ∘ₗ c.perturbationSeries dₕ ∘ₗ c.homotopy := by
  simp [perturbDoubleComplex]

/-- The homotopy after transfer to the total differential. -/
@[simp]
theorem perturbDoubleComplex_homotopy :
    (c.perturbDoubleComplex hh hdₕ htop hbot hsq hanti).homotopy =
      c.homotopy - c.homotopy ∘ₗ c.perturbationSeries dₕ ∘ₗ c.homotopy := by
  simp [perturbDoubleComplex]

end Columns

/-- The transferred differential has the degree of the horizontal differential when the inclusion
and projection have degree zero and the homotopy has the opposite degree. The grading here can
be the total homological grading, the internal grading, or both together. -/
theorem isHomogeneous_doubleComplexDifferential
    {ι : Type*} [AddCommGroup ι] {𝒜 : ι → Submodule R M} {ℬ : ι → Submodule R N} {q : ι}
    (r : ℕ) (hi : LinearMap.IsHomogeneous c.incl ℬ 𝒜 0)
    (hp : LinearMap.IsHomogeneous c.proj 𝒜 ℬ 0)
    (hd : LinearMap.IsHomogeneous dₕ 𝒜 𝒜 q)
    (h : LinearMap.IsHomogeneous c.homotopy 𝒜 𝒜 (-q)) :
    LinearMap.IsHomogeneous (c.doubleComplexDifferential dₕ r) ℬ ℬ q := by
  have hh : LinearMap.IsHomogeneous (c.homotopy * dₕ) 𝒜 𝒜 0 := by
    simpa only [Module.End.mul_eq_comp, add_neg_cancel] using h.comp hd
  refine LinearMap.isHomogeneous_def.2 fun p x hx ↦ ?_
  rw [doubleComplexDifferential, LinearMap.sum_apply]
  refine sum_mem fun l _ ↦ zsmul_mem ?_ _
  have hl := hp.comp ((hd.comp (hh.pow l)).comp hi)
  simp only [smul_zero, zero_add, add_zero] at hl
  exact hl.map_mem hx

/-- If `dₕ` maps into `J M` for an ideal `J`, the transferred differential maps into `J N`. -/
theorem range_doubleComplexDifferential_le {J : Ideal R}
    (hJ : LinearMap.range dₕ ≤ J • (⊤ : Submodule R M)) (r : ℕ) :
    LinearMap.range (c.doubleComplexDifferential dₕ r) ≤ J • (⊤ : Submodule R N) := by
  rintro _ ⟨y, rfl⟩
  rw [doubleComplexDifferential, LinearMap.sum_apply]
  refine sum_mem fun l _ ↦ zsmul_mem ?_ _
  exact Submodule.smul_top_le_comap_smul_top J c.proj (hJ ⟨_, rfl⟩)

end TauCeti.LinearSpecialContraction
