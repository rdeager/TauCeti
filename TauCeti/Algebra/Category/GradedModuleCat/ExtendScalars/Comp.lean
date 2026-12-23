/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.GradedModuleCat.ExtendScalars.Basic
public import TauCeti.RingTheory.GradedAlgebra.Trivial

/-!
# Extension of scalars of graded modules in stages

For graded maps `A → B → C` of `k`-algebras, with `A` and `B` commutative, extending the scalars of
a graded `A`-module `M` to `B` and then to `C` is the same as extending them to `C`: the
isomorphism `C ⊗[B] (B ⊗[A] M) ≅ C ⊗[A] M` preserves total degree. Extension along the identity of
`A` is naturally isomorphic to the identity functor (`TauCeti.GradedModuleCat.extendScalarsIdIso`).

The case `k → A → k` of an augmented graded algebra `A` recovers a graded `k`-module `Q` from the
extended graded `A`-module `A ⊗[k] Q`, as its fibre at the augmentation
(`TauCeti.GradedModuleCat.fiberExtendScalarsIso`).

## Main definitions

* `TauCeti.GradedModuleCat.extendScalarsCompIso`: extension of scalars in stages.
* `TauCeti.GradedModuleCat.fiberExtendScalarsIso`: the fibre of an extended graded module.
-/

public section

noncomputable section

open CategoryTheory TensorProduct

namespace TauCeti.GradedModuleCat

universe v uk uA uB uC

section Comp

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {B : Type uB} [CommRing B] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
  {C : Type uC} [Ring C] [Algebra k C] [Algebra A C] [Algebra B C] [IsScalarTower k A C]
  [IsScalarTower k B C] [IsScalarTower A B C]
  {𝒜 : ℤ → Submodule k A} {ℬ : ℤ → Submodule k B} {𝒞 : ℤ → Submodule k C}
  [GradedAlgebra 𝒜] [GradedAlgebra ℬ] [GradedAlgebra 𝒞]
  (hAB : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A B a ∈ ℬ i)
  (hBC : ∀ ⦃i : ℤ⦄ ⦃b : B⦄, b ∈ ℬ i → algebraMap B C b ∈ 𝒞 i)

/-- The cancellation `c ⊗ₜ (b ⊗ₜ m) ↦ (b • c) ⊗ₜ m` preserves total degree. -/
private theorem isHomogeneous_cancelBaseChange
    (hAC : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A C a ∈ 𝒞 i)
    (M : GradedModuleCat.{v} 𝒜) :
    LinearMap.IsHomogeneous (AlgebraTensorModule.cancelBaseChange A B C C M).toLinearMap
      (extendScalarsObj hBC (extendScalarsObj hAB M)).grading.piece
      (extendScalarsObj hAC M).grading.piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun d z hz ↦ ?_
  rw [add_zero]
  refine extendScalarsObj_piece_le_of_add_eq hBC _ (C := ((extendScalarsObj hAC M).grading.piece
    d).comap ((AlgebraTensorModule.cancelBaseChange A B C C M).toLinearMap.restrictScalars k))
    (fun p q hpq c hc y hy ↦ ?_) hz
  -- Fix `c` and check the second factor on homogeneous pure tensors `b ⊗ₜ m`.
  refine extendScalarsObj_piece_le_of_add_eq hAB M
    (C := ((extendScalarsObj hAC M).grading.piece d).comap
      (((AlgebraTensorModule.cancelBaseChange A B C C M).toLinearMap.restrictScalars k).comp
        ((TensorProduct.mk B C (B ⊗[A] M) c).restrictScalars k)))
    (fun q₁ q₂ hq b hb m hm ↦ ?_) hy
  have h := tmul_mem_extendScalarsObj_piece hAC M (SetLike.GradedMul.mul_mem (hBC hb) hc) hm
  rw [← Algebra.smul_def, show q₁ + p + q₂ = d by omega] at h
  simpa using h

/-- Extension of scalars along `A → B → C` in stages: the isomorphism
`C ⊗[B] (B ⊗[A] M) ≅ C ⊗[A] M` of graded modules, natural in `M`. -/
def extendScalarsCompIso :
    have hAC : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A C a ∈ 𝒞 i := fun _ _ ha ↦ by
      rw [IsScalarTower.algebraMap_apply A B C]
      exact hBC (hAB ha)
    extendScalars.{max uB v} hAB ⋙ extendScalars hBC ≅ extendScalars.{max uB v} hAC := by
  intro hAC
  exact NatIso.ofComponents
    (fun M ↦ isoMk (AlgebraTensorModule.cancelBaseChange A B C C M) fun d z ↦
      (LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff
        (isHomogeneous_cancelBaseChange hAB hBC hAC M) d z).symm)
    fun f ↦ extendScalars_hom_ext hBC _ fun z ↦ by
      induction z using TensorProduct.inductionOn with
      | tmul b m =>
        have hm := AlgebraTensorModule.cancelBaseChange_tmul (R := A) (A := B) (B := C) (1 : C) m b
        have hfm := AlgebraTensorModule.cancelBaseChange_tmul (R := A) (A := B) (B := C) (1 : C)
          (f.hom m) b
        exact hfm.trans (congrArg ((extendScalars hAC).map f).hom hm.symm)
      | add x y hx hy => simp only [tmul_add, map_add, hx, hy]

/-- Extension of scalars in stages on pure tensors. -/
@[simp]
theorem extendScalarsCompIso_hom_app_tmul (M : GradedModuleCat.{max uB v} 𝒜) (c : C) (b : B)
    (m : M) :
    dsimp% only [Functor.comp_obj]
    ((extendScalarsCompIso.{v} hAB hBC).hom.app M).hom (c ⊗ₜ[B] (b ⊗ₜ[A] m)) =
      (b • c) ⊗ₜ[A] m :=
  AlgebraTensorModule.cancelBaseChange_tmul ..

/-- The inverse of extension of scalars in stages on pure tensors. -/
@[simp]
theorem extendScalarsCompIso_inv_app_tmul (M : GradedModuleCat.{max uB v} 𝒜) (c : C) (m : M) :
    dsimp% only [Functor.comp_obj]
    ((extendScalarsCompIso.{v} hAB hBC).inv.app M).hom (c ⊗ₜ[A] m) =
      c ⊗ₜ[B] ((1 : B) ⊗ₜ[A] m) :=
  AlgebraTensorModule.cancelBaseChange_symm_tmul ..

end Comp

section Id

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The multiplication `a ⊗ₜ m ↦ a • m` preserves total degree. -/
private theorem isHomogeneous_lid (h : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A A a ∈ 𝒜 i)
    (M : GradedModuleCat.{v} 𝒜) :
    LinearMap.IsHomogeneous (TensorProduct.lid A M).toLinearMap
      (extendScalarsObj h M).grading.piece M.grading.piece 0 := by
  refine LinearMap.isHomogeneous_def.2 fun d z hz ↦ ?_
  rw [add_zero]
  refine extendScalarsObj_piece_le_of_add_eq h M (C := (M.grading.piece d).comap
    ((TensorProduct.lid A M).toLinearMap.restrictScalars k)) (fun p q hpq a ha m hm ↦ ?_) hz
  subst hpq
  simpa using SetLike.GradedSMul.smul_mem ha hm

/-- Extension of scalars along the identity of a graded algebra is the identity functor. -/
def extendScalarsIdIso (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜] :
    have h : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A A a ∈ 𝒜 i := fun _ _ ha ↦ ha
    extendScalars.{max uA v} h ≅ 𝟭 (GradedModuleCat.{max uA v} 𝒜) := by
  intro h
  exact NatIso.ofComponents
    (fun M ↦ isoMk (M := extendScalarsObj h M) (N := M) (TensorProduct.lid A M) fun d z ↦
      (LinearMap.IsHomogeneous.linearEquiv_mem_piece_iff (isHomogeneous_lid h M) d z).symm)
    fun f ↦ extendScalars_hom_ext h _ fun m ↦ by
      have hm := TensorProduct.lid_tmul m (1 : A)
      have hfm := TensorProduct.lid_tmul (f.hom m) (1 : A)
      rw [one_smul] at hm hfm
      exact hfm.trans (congrArg f.hom hm.symm)

/-- Extension of scalars along the identity is `a ⊗ₜ m ↦ a • m` on pure tensors. -/
@[simp]
theorem extendScalarsIdIso_hom_app_tmul
    (M : GradedModuleCat.{max uA v} 𝒜) (a : A) (m : M) :
    dsimp% only [Functor.id_obj]
    ((extendScalarsIdIso.{v} 𝒜).hom.app M).hom (a ⊗ₜ[A] m) = a • m :=
  TensorProduct.lid_tmul ..

end Id

section Fibre

variable {k : Type uk} [CommRing k] {A : Type uA} [CommRing A] [Algebra k A] [Algebra A k]
  [IsScalarTower k A k] {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜]

/-- The fibre at an augmentation `A → k` of the extended graded `A`-module `A ⊗[k] Q` is the graded
`k`-module `Q`. The hypothesis says that the augmentation kills the pieces of nonzero degree. -/
def fiberExtendScalarsIso
    (hε : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A k a ∈ trivialGrading k k i) :
    extendScalars.{max uk uA v} (algebraMap_mem_of_mem_trivialGrading 𝒜) ⋙ extendScalars hε ≅
      𝟭 (GradedModuleCat.{max uk uA v} (trivialGrading k k)) :=
  extendScalarsCompIso.{max uk v} (algebraMap_mem_of_mem_trivialGrading 𝒜) hε ≪≫
    extendScalarsIdIso.{max uA v} _

-- The tensor product over the coefficient algebra uses its action on the graded module.
attribute [-instance] isModuleBase in
/-- On a graded `k`-module, the identification of the fibre is
`c ⊗ₜ (a ⊗ₜ x) ↦ (ε(a) c) • x`. -/
@[simp]
theorem fiberExtendScalarsIso_hom_app_tmul
    (hε : ∀ ⦃i : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 i → algebraMap A k a ∈ trivialGrading k k i)
    (Q : GradedModuleCat.{max uk uA v} (trivialGrading k k))
    (c : k) (a : A) (x : Q) :
    dsimp% only [Functor.comp_obj, Functor.id_obj]
    ((fiberExtendScalarsIso.{v} hε).hom.app Q).hom (c ⊗ₜ[A] (a ⊗ₜ[k] x)) =
      (a • c) • x := by
  rw [fiberExtendScalarsIso, Iso.trans_hom, NatTrans.comp_app, hom_comp, LinearMap.comp_apply]
  exact (congrArg _ (extendScalarsCompIso_hom_app_tmul ..)).trans
    (extendScalarsIdIso_hom_app_tmul ..)

end Fibre

end TauCeti.GradedModuleCat
