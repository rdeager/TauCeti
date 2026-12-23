/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import TauCeti.Algebra.Module.GradedModule.Coarsen
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Data.Nat.Digits

/-!
# Separating bounded multidegrees by one grading

Give coordinate `i` of `ℕˢ` weight `b ^ s + b ^ i`. Each multidegree `α` of total degree less than
`b` is the only multidegree of its weight, even among multidegrees of arbitrary total degree.
Thus coarsening by `TauCeti.multidegreeWeight` preserves the piece in degree `α`. In a map
preserving this weighted degree, a nonzero coefficient from a generator of degree `α` to one of
degree `β` must have multidegree `γ` with `β + γ = α`. In particular `β ≤ α` coordinatewise.
-/

public section

open Finset

namespace TauCeti

variable {s b : ℕ} {α β γ : Fin s → ℕ}

/-- The additive weight giving coordinate `i` of a multidegree weight `b ^ s + b ^ i`. -/
def multidegreeWeight (b : ℕ) : (Fin s → ℕ) →+ ℕ where
  toFun α := ∑ i, α i * (b ^ s + b ^ (i : ℕ))
  map_zero' := by simp
  map_add' α β := by simp only [Pi.add_apply, add_mul, sum_add_distrib]

/-- The weighted degree as a sum over coordinates. -/
theorem multidegreeWeight_apply (b : ℕ) (α : Fin s → ℕ) :
    multidegreeWeight b α = ∑ i, α i * (b ^ s + b ^ (i : ℕ)) :=
  (rfl)

/-- Separate the sum of powers encoding the coordinates from the total-degree summand. -/
private theorem multidegreeWeight_eq (b : ℕ) (α : Fin s → ℕ) :
    multidegreeWeight b α = (∑ i, α i * b ^ (i : ℕ)) + b ^ s * ∑ i, α i := by
  simp only [multidegreeWeight_apply, mul_add, sum_add_distrib, ← sum_mul]
  rw [add_comm, mul_comm (∑ i, α i)]

/-- A multidegree of total degree less than `b` is determined by its weight.
No bound on the other multidegree is needed. -/
theorem multidegreeWeight_eq_iff (hα : ∑ i, α i < b) :
    multidegreeWeight b β = multidegreeWeight b α ↔ β = α := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  let digits (δ : Fin s → ℕ) (hδ : ∑ i, δ i < b) : Fin s → Fin b := fun i ↦
    ⟨δ i, (single_le_sum (fun j _ ↦ Nat.zero_le (δ j)) (mem_univ i)).trans_lt hδ⟩
  have hlt (δ : Fin s → ℕ) (hδ : ∑ i, δ i < b) : ∑ i, δ i * b ^ (i : ℕ) < b ^ s := by
    simpa only [finFunctionFinEquiv_apply, digits] using (finFunctionFinEquiv (digits δ hδ)).isLt
  rw [multidegreeWeight_eq, multidegreeWeight_eq] at h
  -- The high part alone would exceed the weight of α if β had larger total degree.
  have hβ : ∑ i, β i < b := by
    refine lt_of_le_of_lt ?_ hα
    by_contra! hgt
    have hle := Nat.mul_le_mul_left (b ^ s) (Nat.succ_le_of_lt hgt)
    rw [Nat.mul_succ] at hle
    have := hlt α hα
    omega
  have he : finFunctionFinEquiv (digits β hβ) = finFunctionFinEquiv (digits α hα) := by
    apply Fin.ext
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    exact (Nat.eq_and_eq_of_add_mul_eq (hlt β hβ) (hlt α hα) h).1
  exact funext fun i ↦ congrArg Fin.val (congrFun (finFunctionFinEquiv.injective he) i)

/-- A coefficient of multidegree `γ` in the block from `α` to `β` preserves the weighted
degree exactly when `β + γ = α`, provided the source has total degree less than `b`. -/
theorem multidegreeWeight_add_eq_iff (hα : ∑ i, α i < b) :
    multidegreeWeight b β + multidegreeWeight b γ = multidegreeWeight b α ↔ β + γ = α := by
  rw [← map_add, multidegreeWeight_eq_iff hα]

/-- A block preserving the weighted degree can only decrease the multidegree coordinatewise. -/
theorem le_of_multidegreeWeight_add_eq (hα : ∑ i, α i < b)
    (h : multidegreeWeight b β + multidegreeWeight b γ = multidegreeWeight b α) :
    β ≤ α := by
  rw [← (multidegreeWeight_add_eq_iff hα).mp h]
  exact fun i ↦ Nat.le_add_right (β i) (γ i)

/-- Coarsening a family of submodules by the weight preserves all pieces of total degree below
the base, even if the family has unbounded support. -/
theorem coarsenGrading_multidegreeWeight_apply {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : (Fin s → ℕ) → Submodule R M) (hα : ∑ i, α i < b) :
    coarsenGrading ℳ (multidegreeWeight b) (multidegreeWeight b α) = ℳ α := by
  refine le_antisymm (coarsenGrading_le_iff.mpr fun β h ↦ ?_) (le_coarsenGrading _ _ _)
  rw [(multidegreeWeight_eq_iff hα).mp h]

/-- The coefficient piece for a block from `α` to `β` in the weighted grading is exactly
the piece of multidegree `α - β` if `β ≤ α`, and zero otherwise. -/
theorem coarsenGrading_multidegreeWeight_of_add_eq {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] (ℳ : (Fin s → ℕ) → Submodule R M) (hα : ∑ i, α i < b) {m : ℕ}
    (hm : multidegreeWeight b β + m = multidegreeWeight b α) :
    coarsenGrading ℳ (multidegreeWeight b) m = if β ≤ α then ℳ (α - β) else ⊥ := by
  split_ifs with h
  · have he : β + (α - β) = α := funext fun i ↦ Nat.add_sub_of_le (h i)
    have hw := (multidegreeWeight_add_eq_iff hα).mpr he
    rw [Nat.add_left_cancel (hm.trans hw.symm)]
    exact coarsenGrading_multidegreeWeight_apply ℳ
      ((sum_le_sum fun i _ ↦ Nat.sub_le (α i) (β i)).trans_lt hα)
  · refine bot_unique (coarsenGrading_le_iff.mpr fun γ hγ ↦ ?_)
    rw [← hγ] at hm
    exact (h (le_of_multidegreeWeight_add_eq hα hm)).elim

end TauCeti
