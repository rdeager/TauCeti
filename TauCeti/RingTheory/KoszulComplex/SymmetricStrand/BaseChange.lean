/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.LinearAlgebra.SymmetricAlgebra.IntegerBaseChange
public import TauCeti.RingTheory.KoszulComplex.SymmetricStrand.Basic
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Data.Fin.Tuple.Basic
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct

/-!
# Base change of the Koszul resolution of a symmetric power

For a linear map `σ : N → M` and any commutative `R`-algebra `S`, extending scalars in
`Sym M ⊗ ⋀ N` gives the Koszul complex of `S ⊗ σ`. The comparison preserves the homogeneous
strands, including their augmentations for `N → M → Q`. No flatness or splitting is needed.

## Main results

* `TauCeti.symmetricKoszulBaseChangeEquiv_d` and
  `TauCeti.symmetricKoszulBaseChangeEquiv_augmentation` compare the full complexes.
* `TauCeti.symmetricStrandComplex.baseChangeIso` identifies the scalar extension of a strand
  with the strand of the extended map. The two rings are in the same universe for this bundled
  version. The termwise comparisons allow independent universes.
* `TauCeti.symmetricStrandComplex.baseChangeIso_hom_augmentation` identifies the augmentations.

## References

* Q. Jiang, *Derived projectivizations of complexes*, arXiv:2202.11636v4, Construction 2.19,
  p. 21, equations (2.1)–(2.2), for the strands of maps of finite locally free modules.
-/

public noncomputable section

open scoped TensorProduct
open TensorProduct.AlgebraTensorModule SymmetricAlgebra TauCeti.SymmetricAlgebra

namespace TauCeti

section Terms

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
  (N M : Type*) [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]

/-- Base change in degree `a` of the Koszul complex over the symmetric algebra. -/
def symmetricKoszulBaseChangeEquiv (a : ℕ) :
    S ⊗[R] (SymmetricAlgebra R M ⊗[R] ⋀[R]^a N) ≃ₗ[S]
      SymmetricAlgebra S (S ⊗[R] M) ⊗[S] ⋀[S]^a (S ⊗[R] N) :=
  distribBaseChange R S _ _ ≪≫ₗ TensorProduct.congr
    (scalarTensorBialgEquiv (k := R) (K := S)).toAlgEquiv.toLinearEquiv
    (exteriorPower.baseChangeEquiv R N S a)

/-- The base change comparison on generators of a Koszul term. -/
@[simp]
theorem symmetricKoszulBaseChangeEquiv_tmul_ιMulti (a : ℕ) (s : S)
    (m : SymmetricAlgebra R M) (v : Fin a → N) :
    symmetricKoszulBaseChangeEquiv S N M a (s ⊗ₜ (m ⊗ₜ exteriorPower.ιMulti R a v)) =
      scalarTensorBialgEquiv (k := R) (K := S) (s ⊗ₜ m) ⊗ₜ[S]
        exteriorPower.ιMulti S a (fun i ↦ 1 ⊗ₜ v i) := by
  simp [symmetricKoszulBaseChangeEquiv]

/-- Base change in degree `a` of the strand of total degree `d`. -/
def symmetricStrandBaseChangeEquiv (d : ℤ) (a : ℕ) :
    S ⊗[R] (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N) ≃ₗ[S]
      integerPiece S (S ⊗[R] M) (d - a) ⊗[S] ⋀[S]^a (S ⊗[R] N) :=
  distribBaseChange R S _ _ ≪≫ₗ TensorProduct.congr
    (integerPieceBaseChangeEquiv S M (d - a)) (exteriorPower.baseChangeEquiv R N S a)

/-- The comparison on a strand sends a pure tensor to the tensor of the two comparisons. -/
@[simp]
theorem symmetricStrandBaseChangeEquiv_tmul (d : ℤ) (a : ℕ) (s : S)
    (m : integerPiece R M (d - a)) (y : ⋀[R]^a N) :
    symmetricStrandBaseChangeEquiv S N M d a (s ⊗ₜ (m ⊗ₜ y)) =
      integerPieceBaseChangeEquiv S M (d - a) (s ⊗ₜ m) ⊗ₜ[S]
        exteriorPower.baseChangeEquiv R N S a (1 ⊗ₜ y) := by
  simp [symmetricStrandBaseChangeEquiv]

/-- The comparison on a strand is the restriction of the comparison on the whole complex. -/
theorem rTensor_subtype_symmetricStrandBaseChangeEquiv (d : ℤ) (a : ℕ)
    (x : S ⊗[R] (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N)) :
    (integerPiece S (S ⊗[R] M) (d - a)).subtype.rTensor _
        (symmetricStrandBaseChangeEquiv S N M d a x) =
      symmetricKoszulBaseChangeEquiv S N M a
        (((integerPiece R M (d - a)).subtype.rTensor _).baseChange S x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m y => simp [symmetricKoszulBaseChangeEquiv]

variable {N M} {Q : Type*} [AddCommGroup Q] [Module R Q]

/-- Scalar extension commutes with the Koszul differential of a linear map `N → M`. -/
theorem symmetricKoszulBaseChangeEquiv_d (σ : N →ₗ[R] M) (a : ℕ)
    (x : S ⊗[R] (SymmetricAlgebra R M ⊗[R] ⋀[R]^(a + 1) N)) :
    symmetricKoszulBaseChangeEquiv S N M a
        ((((ι R M ∘ₗ σ).baseChangeKoszulDifferential a).restrictScalars R).baseChange S x) =
      (ι S (S ⊗[R] M) ∘ₗ σ.baseChange S).baseChangeKoszulDifferential a
        (symmetricKoszulBaseChangeEquiv S N M (a + 1) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    induction x using TensorProduct.inductionOn_tmul_ιMulti with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m v =>
      have h (n : M) :
          scalarTensorBialgEquiv (k := R) (K := S) (s ⊗ₜ (m * ι R M n)) =
            scalarTensorBialgEquiv (k := R) (K := S) (s ⊗ₜ m) * ι S (S ⊗[R] M) (1 ⊗ₜ n) := by
        rw [← scalarTensorBialgEquiv_tmul_ι, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one]
      have hv (i : Fin (a + 1)) :
          i.removeNth (fun j ↦ (1 : S) ⊗ₜ[R] v j) = fun j ↦ (1 : S) ⊗ₜ[R] i.removeNth v j :=
        Fin.removeNth_comp (fun y : N ↦ (1 : S) ⊗ₜ[R] y) i v
      simp [LinearMap.baseChangeKoszulDifferential_tmul_ιMulti, TensorProduct.tmul_sum, hv, h]

/-- Scalar extension commutes with the augmentation to the symmetric algebra of `Q`. -/
theorem symmetricKoszulBaseChangeEquiv_augmentation (N : Type*) [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] Q) (x : S ⊗[R] (SymmetricAlgebra R M ⊗[R] ⋀[R]^0 N)) :
    scalarTensorBialgEquiv (k := R) (K := S) ((symmetricKoszulAugmentation N p).baseChange S x) =
      symmetricKoszulAugmentation (S ⊗[R] N) (p.baseChange S)
        (symmetricKoszulBaseChangeEquiv S N M 0 x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    induction x using TensorProduct.inductionOn_tmul_ιMulti with
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul m v =>
      -- In exterior degree zero the empty wedge maps to 1 in both rings.
      simpa using congr($(LinearMap.scalarTensorBialgEquiv_comp_map (S := S) p) (s ⊗ₜ[R] m))

/-- The comparison of strands intertwines the differentials in every degree. -/
theorem symmetricStrandBaseChangeEquiv_d (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ)
    (x : S ⊗[R] (integerPiece R M (d - (a + 1 : ℕ)) ⊗[R] ⋀[R]^(a + 1) N)) :
    symmetricStrandBaseChangeEquiv S N M d a ((symmetricStrandDifferential σ d a).baseChange S x) =
      symmetricStrandDifferential (σ.baseChange S) d a
        (symmetricStrandBaseChangeEquiv S N M d (a + 1) x) := by
  apply DirectSum.subtype_rTensor_injective (integerPiece S (S ⊗[R] M)) _ (d - a)
  rw [rTensor_subtype_symmetricStrandBaseChangeEquiv, rTensor_subtype_symmetricStrandDifferential,
    rTensor_subtype_symmetricStrandBaseChangeEquiv, ← symmetricKoszulBaseChangeEquiv_d]
  congr 1
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    simp only [LinearMap.baseChange_tmul, LinearMap.coe_restrictScalars,
      rTensor_subtype_symmetricStrandDifferential]

/-- The augmentations to `Symᵈ Q` are compatible with scalar extension. -/
theorem symmetricStrandBaseChangeEquiv_augmentation (N : Type*) [AddCommGroup N] [Module R N]
    (p : M →ₗ[R] Q) (d : ℤ)
    (x : S ⊗[R] (integerPiece R M (d - (0 : ℕ)) ⊗[R] ⋀[R]^0 N)) :
    integerPieceBaseChangeEquiv S Q d ((symmetricStrandAugmentation N p d).baseChange S x) =
      symmetricStrandAugmentation (S ⊗[R] N) (p.baseChange S) d
        (symmetricStrandBaseChangeEquiv S N M d 0 x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    apply Subtype.ext
    simp only [LinearMap.baseChange_tmul, coe_integerPieceBaseChangeEquiv_tmul,
      coe_symmetricStrandAugmentation, rTensor_subtype_symmetricStrandBaseChangeEquiv,
      ← symmetricKoszulBaseChangeEquiv_augmentation]

end Terms

namespace symmetricStrandComplex

open CategoryTheory

universe u v

variable {R : Type u} [CommRing R] (S : Type u) [CommRing S] [Algebra R S]
  {N M Q : Type v} [AddCommGroup N] [Module R N] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q]

/-- Extension of scalars of a strand is canonically the strand of the extended linear map. -/
def baseChangeIso (σ : N →ₗ[R] M) (d : ℤ) :
    ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).obj
        (symmetricStrandComplex σ d) ≅ symmetricStrandComplex (σ.baseChange S) d :=
  HomologicalComplex.Hom.isoOfComponents
    (fun a ↦ ModuleCat.extendScalarsAlgebraMapIso
      (ModuleCat.of R (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N)) ≪≫
        (symmetricStrandBaseChangeEquiv (R := R) S N M d a).toModuleIso)
    (by
      rintro i j (rfl : j + 1 = i)
      rw [Functor.mapHomologicalComplex_obj_d, symmetricStrandComplex_d, symmetricStrandComplex_d]
      exact (ModuleCat.extendScalarsAlgebraMapIso_trans_hom_naturality (R := R) (S := S)
        (A := integerPiece R M (d - (j + 1 : ℕ)) ⊗[R] ⋀[R]^(j + 1) N)
        (B := integerPiece R M (d - j) ⊗[R] ⋀[R]^j N)
        (C := integerPiece S (S ⊗[R] M) (d - (j + 1 : ℕ)) ⊗[S] ⋀[S]^(j + 1) (S ⊗[R] N))
        (D := integerPiece S (S ⊗[R] M) (d - j) ⊗[S] ⋀[S]^j (S ⊗[R] N))
        (symmetricStrandDifferential σ d j) (symmetricStrandDifferential (σ.baseChange S) d j)
        (symmetricStrandBaseChangeEquiv (R := R) S N M d (j + 1))
        (symmetricStrandBaseChangeEquiv (R := R) S N M d j)
        (symmetricStrandBaseChangeEquiv_d S σ d j)).symm)

/-- The comparison in degree `a` is induced by base change of the two tensor factors. -/
@[simp]
theorem baseChangeIso_hom_f (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ) :
    (baseChangeIso S σ d).hom.f a =
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R
        (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N)) ≪≫
        (symmetricStrandBaseChangeEquiv (R := R) S N M d a).toModuleIso).hom := by
  rfl

/-- The inverse chain map is given degreewise by the inverse comparisons. -/
@[simp]
theorem baseChangeIso_inv_f (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ) :
    (baseChangeIso S σ d).inv.f a =
      (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R
        (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N)) ≪≫
        (symmetricStrandBaseChangeEquiv (R := R) S N M d a).toModuleIso).inv := by
  rfl

/-- The base-change comparison commutes with the augmentation of a strand. -/
@[reassoc]
theorem baseChangeIso_hom_augmentation {σ : N →ₗ[R] M} {p : M →ₗ[R] Q} (hp : p ∘ₗ σ = 0) (d : ℤ) :
    (baseChangeIso S σ d).hom ≫ symmetricStrandComplexAugmentation
        (σ := σ.baseChange S) (p := p.baseChange S)
        (by rw [← LinearMap.baseChange_comp, hp, LinearMap.baseChange_zero]) d =
      ((ModuleCat.extendScalars (algebraMap R S)).mapHomologicalComplex _).map
          (symmetricStrandComplexAugmentation hp d) ≫
        (HomologicalComplex.singleMapHomologicalComplex _ _ 0).hom.app _ ≫
          (ChainComplex.single₀ _).map
            (ModuleCat.extendScalarsAlgebraMapIso (ModuleCat.of R (integerPiece R Q d)) ≪≫
              (integerPieceBaseChangeEquiv (R := R) S Q d).toModuleIso).hom := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    baseChangeIso_hom_f, symmetricStrandComplexAugmentation_f_zero, ChainComplex.single₀_map_f_zero]
  -- The comparison of single complexes is the identity in degree zero.
  simp only [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    ChainComplex.single₀ObjXSelf, Iso.refl_hom, Iso.refl_inv, CategoryTheory.Functor.map_id,
    Category.id_comp]
  exact (ModuleCat.extendScalarsAlgebraMapIso_trans_hom_naturality (R := R) (S := S)
    (A := integerPiece R M (d - (0 : ℕ)) ⊗[R] ⋀[R]^0 N) (B := integerPiece R Q d)
    (C := integerPiece S (S ⊗[R] M) (d - (0 : ℕ)) ⊗[S] ⋀[S]^0 (S ⊗[R] N))
    (D := integerPiece S (S ⊗[R] Q) d)
    (symmetricStrandAugmentation N p d)
    (symmetricStrandAugmentation (S ⊗[R] N) (p.baseChange S) d)
    (symmetricStrandBaseChangeEquiv (R := R) S N M d 0)
    (integerPieceBaseChangeEquiv (R := R) S Q d)
    (symmetricStrandBaseChangeEquiv_augmentation S N p d)).symm

end symmetricStrandComplex

end TauCeti
