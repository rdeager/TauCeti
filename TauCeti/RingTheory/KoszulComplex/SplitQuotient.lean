/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.LinearAlgebra.SymmetricAlgebra.Functoriality
public import TauCeti.RingTheory.KoszulComplex.BaseChange
import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
import TauCeti.LinearAlgebra.SymmetricAlgebra.Prod

/-!
# The Koszul resolution of the symmetric algebra of a split quotient

Let `0 → N → M → Q → 0` be a split exact sequence of modules over a commutative ring `R`, with `N`
flat, of any rank. The Koszul complex of the composite `N → M → Sym M`, with terms
`Sym M ⊗ ⋀ᵏ N`, is a resolution of `Sym Q`:

`⋯ → Sym M ⊗ ⋀² N → Sym M ⊗ N → Sym M → Sym Q → 0`.

Nothing is assumed about `M` and `Q`. Exactness at `Sym M` and at `Sym Q` holds for every right
exact sequence `N → M → Q → 0`. Exactness in positive degrees uses the splitting. It fails for the
zero map `N → M`, whose Koszul complex has zero differentials.

## Main definitions

* `TauCeti.symmetricKoszulAugmentation`: the augmentation `Sym M ⊗ ⋀⁰ N → Sym Q`.

## Main results

* `TauCeti.exact_baseChangeKoszulDifferential_includeRight_comp_ι`: the Koszul complex
  `(S ⊗ Sym N) ⊗ ⋀ N` is exact in positive degrees for every commutative `R`-algebra `S`.
* `TauCeti.exact_baseChangeKoszulDifferential_ι_comp_of_leftInverse`: exactness in positive degrees
  for a split injection `N → M`.
* `TauCeti.exact_baseChangeKoszulDifferential_symmetricKoszulAugmentation`: exactness at `Sym M`.
* `TauCeti.symmetricKoszulAugmentation_map`: naturality of the augmentation.
* `TauCeti.symmetricKoszulAugmentation_surjective`: exactness at `Sym Q`.

## References

* Q. Jiang, *Derived projectivizations of complexes*, arXiv:2202.11636v4. Construction 2.19,
  p. 21, defines the Koszul complex and its strands in equations (2.1)–(2.2). Construction 2.23,
  p. 22, uses them to resolve the symmetric algebra and the symmetric powers of the quotient
  in a short exact sequence of finite free modules over a commutative ring.
* J. Weyman, *Cohomology of Vector Bundles and Syzygies*, Cambridge University Press, 2003,
  Proposition (5.1.1), for the resolution attached to a subbundle.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti

variable {R N M Q : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup M]
  [Module R M] [AddCommGroup Q] [Module R Q]

/-! ### The augmentation -/

/-- The augmentation `Sym M ⊗ ⋀⁰ N ≃ Sym M → Sym Q` induced by a linear map `p : M → Q`. -/
def symmetricKoszulAugmentation (N : Type*) [AddCommGroup N] [Module R N] (p : M →ₗ[R] Q) :
    SymmetricAlgebra R M ⊗[R] ⋀[R]^0 N →ₗ[R] SymmetricAlgebra R Q :=
  (SymmetricAlgebra.map R p).toLinearMap ∘ₗ
    ((exteriorPower.zeroEquiv R N).baseChange R (SymmetricAlgebra R M) _ _ ≪≫ₗ
      TensorProduct.AlgebraTensorModule.rid R _ _).toLinearMap.restrictScalars R

/-- The augmentation sends `s ⊗ x`, with `x ∈ ⋀⁰ N ≃ R`, to `x` times the image of `s`. -/
@[simp]
theorem symmetricKoszulAugmentation_tmul (p : M →ₗ[R] Q) (s : SymmetricAlgebra R M)
    (x : ⋀[R]^0 N) :
    symmetricKoszulAugmentation N p (s ⊗ₜ x) =
      exteriorPower.zeroEquiv R N x • SymmetricAlgebra.map R p s := by
  simp [symmetricKoszulAugmentation]

/-- The augmentation commutes with a square of linear maps over `R`. -/
theorem symmetricKoszulAugmentation_map {N' M' Q' : Type*} [AddCommGroup N'] [Module R N']
    [AddCommGroup M'] [Module R M'] [AddCommGroup Q'] [Module R Q'] {p : M →ₗ[R] Q}
    {p' : M' →ₗ[R] Q'} {f : M →ₗ[R] M'} {q : Q →ₗ[R] Q'} (g : N →ₗ[R] N')
    (h : p' ∘ₗ f = q ∘ₗ p) (x : SymmetricAlgebra R M ⊗[R] ⋀[R]^0 N) :
    symmetricKoszulAugmentation N' p'
        (TensorProduct.map (SymmetricAlgebra.map R f).toLinearMap (exteriorPower.map 0 g) x) =
      SymmetricAlgebra.map R q (symmetricKoszulAugmentation N p x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s y =>
    have hy : exteriorPower.zeroEquiv R N' (exteriorPower.map 0 g y) =
        exteriorPower.zeroEquiv R N y :=
      LinearMap.congr_fun (exteriorPower.zeroEquiv_naturality g) y
    have hSym : (SymmetricAlgebra.map R p').comp (SymmetricAlgebra.map R f) =
        (SymmetricAlgebra.map R q).comp (SymmetricAlgebra.map R p) := by
      simp only [SymmetricAlgebra.map_comp_map, h]
    simp only [TensorProduct.map_tmul, symmetricKoszulAugmentation_tmul, hy, map_smul,
      AlgHom.toLinearMap_apply, ← AlgHom.comp_apply, hSym]

/-- The augmentation is surjective when `p` is. -/
theorem symmetricKoszulAugmentation_surjective {p : M →ₗ[R] Q} (hp : Function.Surjective p) :
    Function.Surjective (symmetricKoszulAugmentation N p) :=
  (SymmetricAlgebra.map_surjective R p hp).comp (LinearEquiv.surjective _)

/-- **Exactness at `Sym M`.** For a right exact sequence `N → M → Q → 0`, the kernel of the
augmentation is the image of the first Koszul differential. Neither injectivity of `N → M` nor
flatness is needed. -/
theorem exact_baseChangeKoszulDifferential_symmetricKoszulAugmentation {σ : N →ₗ[R] M}
    {p : M →ₗ[R] Q} (hσp : Function.Exact σ p) (hp : Function.Surjective p) :
    Function.Exact ((SymmetricAlgebra.ι R M ∘ₗ σ).baseChangeKoszulDifferential 0)
      (symmetricKoszulAugmentation N p) := by
  intro y
  let e := (exteriorPower.zeroEquiv R N).baseChange R (SymmetricAlgebra R M) _ _ ≪≫ₗ
    TensorProduct.AlgebraTensorModule.rid R _ _
  have hker : symmetricKoszulAugmentation N p y = 0 ↔ e y ∈
      RingHom.ker (SymmetricAlgebra.map R p : SymmetricAlgebra R M →+* SymmetricAlgebra R Q) := by
    simp [symmetricKoszulAugmentation, e]
  rw [hker, SymmetricAlgebra.ker_map_eq_span_of_exact hσp hp,
    ← LinearMap.map_range_baseChangeKoszulDifferential_zero]
  exact e.injective.mem_set_image

/-! ### Exactness in positive degrees -/

/-- For `N` flat over `R` and every commutative `R`-algebra `S`, the Koszul complex
`(S ⊗ Sym N) ⊗ ⋀ N` of the generators is exact in positive degrees. No flatness of `S` is needed:
over the base ring `S` it is the Koszul complex of the symmetric algebra of `S ⊗ N`. -/
theorem exact_baseChangeKoszulDifferential_includeRight_comp_ι [Module.Flat R N] (S : Type*)
    [CommRing S] [Algebra R S] (k : ℕ) :
    let ℓ : N →ₗ[R] S ⊗[R] SymmetricAlgebra R N :=
      Algebra.TensorProduct.includeRight.toLinearMap ∘ₗ SymmetricAlgebra.ι R N
    Function.Exact (ℓ.baseChangeKoszulDifferential (k + 1)) (ℓ.baseChangeKoszulDifferential k) := by
  intro ℓ
  rw [← LinearMap.exact_baseChangeKoszulDifferential_liftBaseChange_iff ℓ S]
  let e : S ⊗[R] SymmetricAlgebra R N ≃ₐ[S] SymmetricAlgebra S (S ⊗[R] N) :=
    (SymmetricAlgebra.scalarTensorBialgEquiv (k := R) (K := S) (M := N)).toAlgEquiv
  have he : e.toAlgHom.toLinearMap ∘ₗ ℓ.liftBaseChange S = SymmetricAlgebra.ι S (S ⊗[R] N) := by
    ext n
    simp [e, ℓ]
  refine LinearMap.exact_baseChangeKoszulDifferential_of_retract e.toAlgHom e.symm.toAlgHom
    LinearMap.id LinearMap.id (by ext; simp) (LinearMap.comp_id _) (by rw [he, LinearMap.comp_id])
    ?_ k (exact_baseChangeKoszulDifferential_symmetricAlgebra k)
  rw [← he]
  ext
  simp

/-- **Exactness in positive degrees for a split injection.** If `N` is flat and `σ : N → M` has a
linear retraction, the Koszul complex `Sym M ⊗ ⋀ N` is exact in positive degrees. -/
theorem exact_baseChangeKoszulDifferential_ι_comp_of_leftInverse [Module.Flat R N] {σ : N →ₗ[R] M}
    {r : M →ₗ[R] N} (hr : r ∘ₗ σ = LinearMap.id) (k : ℕ) :
    Function.Exact ((SymmetricAlgebra.ι R M ∘ₗ σ).baseChangeKoszulDifferential (k + 1))
      ((SymmetricAlgebra.ι R M ∘ₗ σ).baseChangeKoszulDifferential k) := by
  have hrσ (x : N) : r (σ x) = x := LinearMap.congr_fun hr x
  -- `M` is a retract of `M × N`, compatibly with `N`.
  let i : M →ₗ[R] M × N := (LinearMap.id - σ ∘ₗ r).prod r
  let j : M × N →ₗ[R] M := (LinearMap.id - σ ∘ₗ r).coprod σ
  have hji : j ∘ₗ i = LinearMap.id := by
    ext m
    simp [i, j, hrσ]
  -- Over `S = Sym M`, the product has symmetric algebra `Sym_S (S ⊗ N)`.
  let e := SymmetricAlgebra.prodEquiv R M N
  refine LinearMap.exact_baseChangeKoszulDifferential_of_retract
    (e.toAlgHom.comp (SymmetricAlgebra.map R i)) ((SymmetricAlgebra.map R j).comp e.symm.toAlgHom)
    LinearMap.id LinearMap.id ?_ (LinearMap.comp_id _) ?_ ?_ k
    (exact_baseChangeKoszulDifferential_includeRight_comp_ι (SymmetricAlgebra R M) k)
  · ext m
    simpa using congr(SymmetricAlgebra.ι R M ($hji m))
  · ext x
    simp [e, i, hrσ]
  · ext x
    simp [e, j]

end TauCeti
