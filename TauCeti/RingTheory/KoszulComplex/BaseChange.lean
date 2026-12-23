/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic
public import TauCeti.RingTheory.KoszulComplex.Regular
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.ExtensionFiltration
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct
import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
import TauCeti.LinearAlgebra.SymmetricAlgebra.RegularSequence
import TauCeti.RingTheory.Flat.EquationalCriterion

/-!
# The Koszul complex with coefficients in an algebra

Let `V` be a module over a commutative ring `R`, `A` a commutative `R`-algebra and `ℓ : V → A` a
linear map. The Koszul complex of `ℓ` with coefficients in `A` is `⋯ → A ⊗ ⋀² V → A ⊗ V → A`,
with differential
`a ⊗ v₀ ∧ ⋯ ∧ vₖ ↦ ∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`
(`LinearMap.baseChangeKoszulDifferential_tmul_ιMulti`). It is the Koszul complex of the `A`-linear
functional `A ⊗ V → A` extending `ℓ`, read through the base change `A ⊗ ⋀ᵏ V ≃ ⋀ᵏ_A (A ⊗ V)` of
exterior powers, so it squares to zero.

In a finite basis `(bᵢ)` of `V`, it is the Koszul complex of the sequence `ℓ(bᵢ)` of `A`, so it is
exact in positive degrees when that sequence is weakly regular
(`LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`). For an infinite basis it is
enough that every finite set of indices lies in a finite list along which the values are weakly
regular (`LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular`). When `A`
is graded and `ℓ` takes values in degree `d`, the differential raises the degree in `A` by `d`
(`LinearMap.rTensor_proj_baseChangeKoszulDifferential`).

The main example is the symmetric algebra `A = Sym V` with its generators `ℓ = ι`. When `V` is free,
of any rank, a basis of `V` makes `Sym V` a polynomial ring in the `ι bᵢ`, so the complex
`Sym V ⊗ ⋀ V` is exact in positive degrees. The same holds for every flat module `V`
(`TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`), by the equational criterion for
flatness in the form `Module.Flat.exists_comp_eq_and_apply_eq_zero`. This complex is the
associated graded of the standard complex `U(𝔤) ⊗ ⋀ 𝔤` of a Lie algebra for the PBW filtration, and
its exactness is the input for the exactness of the standard complex.

## Main definitions

* `LinearMap.baseChangeKoszulDifferential ℓ k`: the differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V`.

## Main results

* `LinearMap.baseChangeKoszulDifferential_tmul_ιMulti`: the differential on `a ⊗ v₀ ∧ ⋯ ∧ vₖ`.
* `LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential`: it squares to zero.
* `LinearMap.exact_baseChangeKoszulDifferential_of_isWeaklyRegular`: exactness in positive degrees
  when `ℓ` sends a basis to a weakly regular sequence.
* `LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular`: the version for a
  basis of any size.
* `LinearMap.baseChangeKoszulDifferential_map`: naturality in the module and the algebra.
* `LinearMap.rTensor_proj_baseChangeKoszulDifferential`,
  `LinearMap.rTensor_proj_baseChangeKoszulDifferential_of_not_le`: for `ℓ` with values in degree
  `d` of a graded algebra, the differential raises degrees by `d`.
* `TauCeti.exact_baseChangeKoszulDifferential_symmetricAlgebra`: for `V` flat, the Koszul complex
  `Sym V ⊗ ⋀ V` is exact in positive degrees.

## References

* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §4.5
  and §7.7.
-/

public section

noncomputable section

open scoped TensorProduct

namespace LinearMap

open TauCeti

variable {R V A : Type*} [CommRing R] [AddCommGroup V] [Module R V] [CommRing A] [Algebra R A]
  (ℓ : V →ₗ[R] A)

/-- The Koszul differential `A ⊗ ⋀ᵏ⁺¹ V → A ⊗ ⋀ᵏ V` of a linear map `ℓ : V → A` into a
commutative algebra, `a ⊗ v₀ ∧ ⋯ ∧ vₖ ↦ ∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`
(`baseChangeKoszulDifferential_tmul_ιMulti`): the Koszul differential of the `A`-linear
functional `A ⊗ V → A` extending `ℓ`, transported along the base change of exterior powers. -/
def baseChangeKoszulDifferential (k : ℕ) :
    A ⊗[R] ⋀[R]^(k + 1) V →ₗ[A] A ⊗[R] ⋀[R]^k V :=
  (exteriorPower.baseChangeEquiv R V A k).symm.toLinearMap ∘ₗ
    koszulDifferential (ℓ.liftBaseChange A) k ∘ₗ
      (exteriorPower.baseChangeEquiv R V A (k + 1)).toLinearMap

/-- The base change of exterior powers carries the differential of `ℓ` to the Koszul
differential of the functional extending `ℓ`. -/
theorem koszulDifferential_comp_baseChangeEquiv (k : ℕ) :
    koszulDifferential (ℓ.liftBaseChange A) k ∘ₗ
        (exteriorPower.baseChangeEquiv R V A (k + 1)).toLinearMap =
      (exteriorPower.baseChangeEquiv R V A k).toLinearMap ∘ₗ baseChangeKoszulDifferential ℓ k :=
  LinearMap.ext fun x ↦ by simp [baseChangeKoszulDifferential]

/-- **The Koszul differential with coefficients in `A`** on `a ⊗ v₀ ∧ ⋯ ∧ vₖ` is
`∑ᵢ (-1) ^ i a ℓ(vᵢ) ⊗ v₀ ∧ ⋯ ∧ v̂ᵢ ∧ ⋯ ∧ vₖ`. -/
theorem baseChangeKoszulDifferential_tmul_ιMulti (k : ℕ) (a : A) (v : Fin (k + 1) → V) :
    baseChangeKoszulDifferential ℓ k (a ⊗ₜ exteriorPower.ιMulti R (k + 1) v) =
      ∑ i : Fin (k + 1), (-1 : ℤ) ^ (i : ℕ) •
        (a * ℓ (v i)) ⊗ₜ exteriorPower.ιMulti R k (i.removeNth v) := by
  simp only [baseChangeKoszulDifferential, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul, koszulDifferential_ιMulti,
    LinearMap.liftBaseChange_tmul, one_smul, Finset.smul_sum, map_sum, smul_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := exteriorPower.baseChangeEquiv_symm_ιMulti_tmul (R := R) (fun _ ↦ (1 : A))
    (i.removeNth v)
  rw [Finset.prod_const_one] at h
  rw [Fin.removeNth_comp (fun x : V ↦ (1 : A) ⊗ₜ[R] x) i v, h]
  simp [TensorProduct.smul_tmul', mul_left_comm]

/-- The Koszul differential with coefficients in `A` squares to zero. -/
@[simp]
theorem baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential (k : ℕ) :
    baseChangeKoszulDifferential ℓ k ∘ₗ baseChangeKoszulDifferential ℓ (k + 1) = 0 :=
  LinearMap.ext fun x ↦ by simp [baseChangeKoszulDifferential]

/-- The Koszul differential with coefficients in `A` squares to zero, elementwise. -/
@[simp]
theorem baseChangeKoszulDifferential_baseChangeKoszulDifferential (k : ℕ)
    (x : A ⊗[R] ⋀[R]^(k + 2) V) :
    baseChangeKoszulDifferential ℓ k (baseChangeKoszulDifferential ℓ (k + 1) x) = 0 :=
  LinearMap.congr_fun (ℓ.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential k) x

/-- Exactness of the Koszul complex of `ℓ` with coefficients in `A` is exactness of the Koszul
complex of the functional `A ⊗ V → A` extending `ℓ`. -/
theorem exact_baseChangeKoszulDifferential_iff (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) ↔
      Function.Exact (koszulDifferential (ℓ.liftBaseChange A) (k + 1))
        (koszulDifferential (ℓ.liftBaseChange A) k) :=
  (Function.Exact.iff_of_ladder_linearEquiv (koszulDifferential_comp_baseChangeEquiv ℓ (k + 1))
    (koszulDifferential_comp_baseChangeEquiv ℓ k)).symm

/-- **Exactness of the Koszul complex with coefficients in `A`, in any rank.** Let `b` be a basis of
`V`. Suppose that every finite set of indices is contained in a finite list `l` such that the values
`ℓ (b i)`, for `i` in `l`, form a weakly regular sequence of `A`. Then the Koszul complex of `ℓ`
with coefficients in `A` is exact in positive degrees. -/
theorem exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular {ι : Type*}
    (b : Module.Basis ι R V)
    (hb : ∀ s : Finset ι, ∃ l : List ι, (∀ i ∈ s, i ∈ l) ∧
      RingTheory.Sequence.IsWeaklyRegular A (l.map (ℓ ∘ b))) (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) := by
  have hℓ : ℓ.liftBaseChange A ∘ b.baseChange A = ℓ ∘ b := by
    ext i
    simp
  rw [exact_baseChangeKoszulDifferential_iff]
  exact exact_koszulDifferential_of_forall_exists_isWeaklyRegular (b.baseChange A) (by rwa [hℓ]) k

/-- **Exactness of the Koszul complex with coefficients in `A`.** If `ℓ` sends a basis of `V`
to a weakly regular sequence of `A`, the Koszul complex of `ℓ` with coefficients in `A` is exact in
positive degrees: in the basis `1 ⊗ bᵢ` of `A ⊗ V`, it is the Koszul complex of that sequence. -/
theorem exact_baseChangeKoszulDifferential_of_isWeaklyRegular {n : ℕ}
    (b : Module.Basis (Fin n) R V)
    (hb : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn (ℓ ∘ b))) (k : ℕ) :
    Function.Exact (baseChangeKoszulDifferential ℓ (k + 1)) (baseChangeKoszulDifferential ℓ k) :=
  exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular ℓ b
    (fun _ ↦ ⟨List.finRange n, by simp, by rwa [← List.ofFn_eq_map]⟩) k

/-- **Naturality of the Koszul differential in the module and the coefficients.** If an algebra map
`α : A → B` and a linear map `g : V → W` satisfy `α ∘ ℓ = ℓ' ∘ g`, then the maps `α ⊗ ⋀ g` commute
with the Koszul differentials of `ℓ` and `ℓ'`. -/
theorem baseChangeKoszulDifferential_map {W B : Type*} [AddCommGroup W] [Module R W] [CommRing B]
    [Algebra R B] {ℓ : V →ₗ[R] A} {ℓ' : W →ₗ[R] B} {α : A →ₐ[R] B} {g : V →ₗ[R] W}
    (h : α.toLinearMap ∘ₗ ℓ = ℓ' ∘ₗ g) (k : ℕ) (x : A ⊗[R] ⋀[R]^(k + 1) V) :
    baseChangeKoszulDifferential ℓ' k
        (TensorProduct.map α.toLinearMap (exteriorPower.map (k + 1) g) x) =
      TensorProduct.map α.toLinearMap (exteriorPower.map k g)
        (baseChangeKoszulDifferential ℓ k x) := by
  induction x using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    have hℓ (i : Fin (k + 1)) : α (ℓ (v i)) = ℓ' (g (v i)) := LinearMap.congr_fun h (v i)
    have hg (i : Fin (k + 1)) : i.removeNth (g ∘ v) = g ∘ i.removeNth v := Fin.removeNth_comp g i v
    simp [baseChangeKoszulDifferential_tmul_ιMulti, exteriorPower.map_apply_ιMulti, hℓ, hg]

section Graded

variable {ι : Type*} [DecidableEq ι] {𝒜 : ι → Submodule R A} {d : ι}

/-- If `ℓ` takes values in degree `d` of a graded algebra `A`, the Koszul differential with
coefficients in `A` raises the degree in `A` by `d`: the component of degree `m + d` of the
differential of `t` is the differential of the component of degree `m` of `t`. -/
theorem rTensor_proj_baseChangeKoszulDifferential [AddRightCancelMonoid ι] [GradedAlgebra 𝒜]
    (hℓ : ∀ v, ℓ v ∈ 𝒜 d) (m : ι) (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 (m + d)).rTensor _ (baseChangeKoszulDifferential ℓ k t) =
      baseChangeKoszulDifferential ℓ k ((GradedAlgebra.proj 𝒜 m).rTensor _ t) := by
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul,
      GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 (hℓ _)]

/-- If `ℓ` takes values in degree `d` of an algebra `A` graded by a canonically ordered monoid,
the Koszul differential with coefficients in `A` has no component in the degrees `n` with
`d ≰ n`. -/
theorem rTensor_proj_baseChangeKoszulDifferential_of_not_le [AddCommMonoid ι] [PartialOrder ι]
    [CanonicallyOrderedAdd ι] [GradedAlgebra 𝒜] (hℓ : ∀ v, ℓ v ∈ 𝒜 d) {n : ι} (hn : ¬d ≤ n)
    (k : ℕ) (t : A ⊗[R] ⋀[R]^(k + 1) V) :
    (GradedAlgebra.proj 𝒜 n).rTensor _ (baseChangeKoszulDifferential ℓ k t) = 0 := by
  induction t using TensorProduct.inductionOn_tmul_ιMulti with
  | add a b ha hb => simp only [map_add, ha, hb, add_zero]
  | tmul a v =>
    simp only [rTensor_tmul, baseChangeKoszulDifferential_tmul_ιMulti, map_sum, map_zsmul,
      GradedAlgebra.proj_apply, DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 (hℓ _) hn,
      TensorProduct.zero_tmul, smul_zero, Finset.sum_const_zero]

end Graded

end LinearMap

namespace TauCeti

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- For a surjection `p : F → V`, a submodule contains the kernel of
`Sym F ⊗ ⋀ᵏ F → Sym V ⊗ ⋀ᵏ V` as soon as it contains the `a ι(m) ⊗ w` with `p m = 0` and the
`a ⊗ v₁ ∧ ⋯ ∧ vₖ` with `p vᵢ = 0` for some `i`. -/
private theorem ker_map_symmetricAlgebra_exteriorPower_le {F : Type*} [AddCommGroup F] [Module R F]
    {p : F →ₗ[R] V} (hp : Function.Surjective p) {k : ℕ}
    {Z : Submodule R (SymmetricAlgebra R F ⊗[R] ⋀[R]^k F)}
    (hl : ∀ m, p m = 0 → ∀ a w, (a * SymmetricAlgebra.ι R F m) ⊗ₜ w ∈ Z)
    (hr : ∀ (v : Fin k → F) i, p (v i) = 0 → ∀ a, a ⊗ₜ exteriorPower.ιMulti R k v ∈ Z) :
    LinearMap.ker (TensorProduct.map (SymmetricAlgebra.map R p).toLinearMap
      (exteriorPower.map k p)) ≤ Z := by
  have hs (s : SymmetricAlgebra R F) (h : SymmetricAlgebra.map R p s = 0) (a w) :
      (a * s) ⊗ₜ w ∈ Z := by
    rw [← AlgHom.coe_toRingHom, ← RingHom.mem_ker,
      SymmetricAlgebra.ker_map_of_surjective p hp] at h
    induction h using Submodule.span_induction generalizing a with
    | zero => simp
    | add s t _ _ hs ht => rw [mul_add, TensorProduct.add_tmul]; exact add_mem (hs a) (ht a)
    | smul c s _ hs => rw [smul_eq_mul, ← mul_assoc]; exact hs _
    | mem s h =>
      obtain ⟨m, hm, rfl⟩ := h
      exact hl m (LinearMap.mem_ker.1 hm) a w
  have hS : Function.Surjective (SymmetricAlgebra.map R p).toLinearMap := by
    simpa using SymmetricAlgebra.map_surjective R p hp
  rw [TensorProduct.map_ker (LinearMap.exact_subtype_ker_map _) hS
    (LinearMap.exact_subtype_ker_map _) (exteriorPower.map_surjective hp), LinearMap.lTensor,
    LinearMap.rTensor, TensorProduct.range_map_eq_span_tmul, TensorProduct.range_map_eq_span_tmul,
    sup_le_iff, Submodule.span_le, Submodule.span_le]
  constructor
  · rintro _ ⟨a, ⟨w, hw⟩, rfl⟩
    rw [LinearMap.id_apply, Submodule.subtype_apply, SetLike.mem_coe]
    rw [exteriorPower.ker_map_of_surjective hp] at hw
    refine (Submodule.exteriorPowerFiltration_le_iff (P := Z.comap (TensorProduct.mk R _ _ a))).2
      (fun v t ht hv ↦ ?_) hw
    obtain ⟨i, hi⟩ := Finset.card_pos.1 ht
    rw [Submodule.mem_comap, TensorProduct.mk_apply]
    exact hr v i (LinearMap.mem_ker.1 (hv i hi)) a
  · rintro _ ⟨s, w, rfl⟩
    rw [LinearMap.id_apply, Submodule.subtype_apply, SetLike.mem_coe]
    simpa using hs s (LinearMap.mem_ker.1 s.property) 1 w

/-- For a surjection `p : F → V` from a projective module onto a flat module, each element of the
kernel of `Sym F ⊗ ⋀ᵏ F → Sym V ⊗ ⋀ᵏ V` is killed by the map induced by some endomorphism `h` of
`F` over `V`. -/
private theorem exists_comp_eq_and_map_eq_zero [Module.Flat R V] {F : Type*} [AddCommGroup F]
    [Module R F] [Module.Projective R F] {p : F →ₗ[R] V} (hp : Function.Surjective p) {k : ℕ}
    {x : SymmetricAlgebra R F ⊗[R] ⋀[R]^k F}
    (hx : TensorProduct.map (SymmetricAlgebra.map R p).toLinearMap (exteriorPower.map k p) x = 0) :
    ∃ h : F →ₗ[R] F, p ∘ₗ h = p ∧
      TensorProduct.map (SymmetricAlgebra.map R h).toLinearMap (exteriorPower.map k h) x = 0 := by
  let T (h : F →ₗ[R] F) :=
    TensorProduct.map (SymmetricAlgebra.map R h).toLinearMap (exteriorPower.map k h)
  have hT (h g : F →ₗ[R] F) (y) : T (h ∘ₗ g) y = T h (T g y) := by
    simp only [T]
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, ← AlgHom.comp_toLinearMap,
      SymmetricAlgebra.map_comp_map, ← exteriorPower.map_comp]
  -- The elements that can still be killed after any endomorphism over `V` form a submodule: to kill
  -- a sum, first kill one term, then the image of the other.
  let Z : Submodule R (SymmetricAlgebra R F ⊗[R] ⋀[R]^k F) :=
    { carrier := {y | ∀ g, p ∘ₗ g = p → ∃ h, p ∘ₗ h = p ∧ T h (T g y) = 0}
      zero_mem' := fun g hg ↦ ⟨g, hg, by simp⟩
      add_mem' := fun {y y'} hy hy' g hg ↦ by
        obtain ⟨h, hh, hy⟩ := hy g hg
        obtain ⟨h', hh', hy'⟩ := hy' (h ∘ₗ g) (by rw [← LinearMap.comp_assoc, hh, hg])
        refine ⟨h' ∘ₗ h, by rw [← LinearMap.comp_assoc, hh', hh], ?_⟩
        rw [map_add, map_add, hT, hy, map_zero, zero_add, hT, ← hT h g, hy']
      smul_mem' := fun r y hy g hg ↦ (hy g hg).imp fun h hh ↦
        ⟨hh.1, by rw [map_smul, map_smul, hh.2, smul_zero]⟩ }
  have hZ (y) : y ∈ Z ↔ ∀ g, p ∘ₗ g = p → ∃ h, p ∘ₗ h = p ∧ T h (T g y) = 0 := Iff.rfl
  have hxZ : x ∈ Z := by
    refine ker_map_symmetricAlgebra_exteriorPower_le hp
      (fun m hm a w ↦ (hZ _).2 fun g hg ↦ ?_) (fun v i hi a ↦ (hZ _).2 fun g hg ↦ ?_)
      (LinearMap.mem_ker.2 hx)
    · obtain ⟨h, hh, hm⟩ :=
        Module.Flat.exists_comp_eq_and_apply_eq_zero hp ((LinearMap.congr_fun hg m).trans hm)
      exact ⟨h, hh, by simp [T, hm]⟩
    · obtain ⟨h, hh, hi⟩ :=
        Module.Flat.exists_comp_eq_and_apply_eq_zero hp ((LinearMap.congr_fun hg (v i)).trans hi)
      refine ⟨h, hh, ?_⟩
      simp only [T, TensorProduct.map_tmul, exteriorPower.map_apply_ιMulti]
      rw [AlternatingMap.map_coord_zero _ i hi, TensorProduct.tmul_zero]
  obtain ⟨h, hh, hx⟩ := (hZ x).1 hxZ LinearMap.id (LinearMap.comp_id p)
  exact ⟨h, hh, by simpa [T] using hx⟩

/-- **The Koszul complex of a symmetric algebra is exact in positive degrees.** For a flat module
`V` over `R`, the Koszul differentials
`Sym V ⊗ ⋀ᵏ⁺² V → Sym V ⊗ ⋀ᵏ⁺¹ V → Sym V ⊗ ⋀ᵏ V` of the generators `ι : V → Sym V` are exact. -/
theorem exact_baseChangeKoszulDifferential_symmetricAlgebra [Module.Flat R V] (k : ℕ) :
    Function.Exact ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R V).baseChangeKoszulDifferential k) := by
  let p : (V →₀ R) →ₗ[R] V := Finsupp.linearCombination R id
  have hp : Function.Surjective p := Finsupp.linearCombination_id_surjective R V
  have hfree : Function.Exact
      ((SymmetricAlgebra.ι R (V →₀ R)).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R (V →₀ R)).baseChangeKoszulDifferential k) :=
    LinearMap.exact_baseChangeKoszulDifferential_of_forall_exists_isWeaklyRegular _
      Finsupp.basisSingleOne (fun s ↦ ⟨s.toList, by simp,
        Module.Basis.isWeaklyRegular_map_symmetricAlgebra_ι _ _ s.nodup_toList⟩) k
  refine LinearMap.exact_of_comp_of_mem_range
    (LinearMap.baseChangeKoszulDifferential_comp_baseChangeKoszulDifferential _ k) fun z hz ↦ ?_
  -- Lift the cycle `z` to `Sym F ⊗ ⋀ᵏ⁺¹ F` for the free module `F = V →₀ R`. Some endomorphism `h`
  -- of `F` over `V` kills the differential of the lift, so it maps the lift to a boundary.
  have hS : Function.Surjective (SymmetricAlgebra.map R p).toLinearMap := by
    simpa using SymmetricAlgebra.map_surjective R p hp
  obtain ⟨z, rfl⟩ := TensorProduct.map_surjective hS (exteriorPower.map_surjective hp) z
  rw [LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R p)] at hz
  obtain ⟨h, hh, hz⟩ := exists_comp_eq_and_map_eq_zero hp hz
  rw [← LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R h)] at hz
  obtain ⟨y, hy⟩ := (hfree _).1 hz
  refine ⟨TensorProduct.map (SymmetricAlgebra.map R p).toLinearMap (exteriorPower.map (k + 2) p) y,
    ?_⟩
  rw [LinearMap.baseChangeKoszulDifferential_map (SymmetricAlgebra.map_comp_ι R p), hy,
    ← LinearMap.comp_apply, ← TensorProduct.map_comp, ← AlgHom.comp_toLinearMap,
    SymmetricAlgebra.map_comp_map, ← exteriorPower.map_comp, hh]

end TauCeti
