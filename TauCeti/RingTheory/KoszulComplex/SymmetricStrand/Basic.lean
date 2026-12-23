/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import TauCeti.LinearAlgebra.SymmetricAlgebra.IntegerGrading
public import TauCeti.RingTheory.KoszulComplex.SplitQuotient
public import TauCeti.RingTheory.KoszulComplex.Strand
import TauCeti.Algebra.Homology.ChainComplex.Exact
import TauCeti.LinearAlgebra.ExteriorPower.TensorProduct

/-!
# Koszul resolutions of symmetric powers

Let `σ : N → M` be a linear map of modules over a commutative ring `R`. The Koszul complex
`Sym M ⊗ ⋀ N` of the composite `N → M → Sym M` is the direct sum over `d` of the strands

`⋯ → Symᵈ⁻² M ⊗ ⋀² N → Symᵈ⁻¹ M ⊗ N → Symᵈ M`.

If `0 → N → M → Q → 0` is a split exact sequence with `N` flat, of any rank, the strand of degree
`d` is a resolution of `Symᵈ Q`.

The degrees are integers and symmetric powers of negative degree are zero
(`TauCeti.SymmetricAlgebra.integerPiece`), so that all terms and differentials have the same form.
In particular the terms with `a > d` vanish.

## Main definitions

* `TauCeti.symmetricStrandDifferential σ d a`: the differential
  `Symᵈ⁻ᵃ⁻¹ M ⊗ ⋀ᵃ⁺¹ N → Symᵈ⁻ᵃ M ⊗ ⋀ᵃ N`.
* `TauCeti.symmetricStrandAugmentation N p d`: the augmentation `Symᵈ M ⊗ ⋀⁰ N → Symᵈ Q`.
* `TauCeti.symmetricStrandComplex σ d`: the strand of degree `d` as a chain complex.
* `TauCeti.symmetricStrandComplex.map`: the chain map induced by a commuting square.

## Main results

* `TauCeti.exact_symmetricStrandDifferential`: exactness in positive degrees for a split injection.
* `TauCeti.exact_symmetricStrandDifferential_symmetricStrandAugmentation`: exactness at `Symᵈ M` for
  a right exact sequence.
* `TauCeti.quasiIso_symmetricStrandComplexAugmentation`: the resolution of `Symᵈ Q`.
* `TauCeti.symmetricStrandComplex.map_augmentation`: naturality of the augmented complex.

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
open TauCeti.SymmetricAlgebra

namespace TauCeti

section Module

variable {R N M Q : Type*} [CommRing R] [AddCommGroup N] [Module R N] [AddCommGroup M]
  [Module R M] [AddCommGroup Q] [Module R Q]

private theorem sub_succ_add_one (d : ℤ) (a : ℕ) : d - (a + 1 : ℕ) + 1 = d - a := by
  lia

private theorem ι_comp_mem_integerPiece_one (σ : N →ₗ[R] M) (x : N) :
    (SymmetricAlgebra.ι R M ∘ₗ σ) x ∈ integerPiece R M 1 :=
  ι_mem_integerPiece_one R M (σ x)

/-- The differential `Symᵈ⁻ᵃ⁻¹ M ⊗ ⋀ᵃ⁺¹ N → Symᵈ⁻ᵃ M ⊗ ⋀ᵃ N` of the strand of degree `d` of the
Koszul complex of a linear map `σ : N → M`. -/
def symmetricStrandDifferential (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ) :
    integerPiece R M (d - (a + 1 : ℕ)) ⊗[R] ⋀[R]^(a + 1) N →ₗ[R]
      integerPiece R M (d - a) ⊗[R] ⋀[R]^a N :=
  (SymmetricAlgebra.ι R M ∘ₗ σ).strandKoszulDifferential (integerPiece R M) _ _ a

/-- The inclusion of the strand of degree `d` in `Sym M ⊗ ⋀ N` commutes with the differentials. -/
theorem rTensor_subtype_symmetricStrandDifferential (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ)
    (x : integerPiece R M (d - (a + 1 : ℕ)) ⊗[R] ⋀[R]^(a + 1) N) :
    (integerPiece R M (d - a)).subtype.rTensor _ (symmetricStrandDifferential σ d a x) =
      (SymmetricAlgebra.ι R M ∘ₗ σ).baseChangeKoszulDifferential a
        ((integerPiece R M (d - (a + 1 : ℕ))).subtype.rTensor _ x) :=
  LinearMap.rTensor_subtype_strandKoszulDifferential (ι_comp_mem_integerPiece_one σ)
    (sub_succ_add_one d a) a x

/-- The differentials of a strand compose to zero, for every linear map `σ`. -/
theorem symmetricStrandDifferential_comp_symmetricStrandDifferential (σ : N →ₗ[R] M) (d : ℤ)
    (a : ℕ) : symmetricStrandDifferential σ d a ∘ₗ symmetricStrandDifferential σ d (a + 1) = 0 :=
  LinearMap.strandKoszulDifferential_comp_strandKoszulDifferential (ι_comp_mem_integerPiece_one σ)
    (sub_succ_add_one d (a + 1)) (sub_succ_add_one d a) a

/-- **Exactness of the strands in positive degrees.** If `N` is flat and `σ : N → M` has a linear
retraction, then `Symᵈ⁻ᵃ⁻² M ⊗ ⋀ᵃ⁺² N → Symᵈ⁻ᵃ⁻¹ M ⊗ ⋀ᵃ⁺¹ N → Symᵈ⁻ᵃ M ⊗ ⋀ᵃ N` is exact. -/
theorem exact_symmetricStrandDifferential [Module.Flat R N] {σ : N →ₗ[R] M} {r : M →ₗ[R] N}
    (hr : r ∘ₗ σ = LinearMap.id) (d : ℤ) (a : ℕ) :
    Function.Exact (symmetricStrandDifferential σ d (a + 1)) (symmetricStrandDifferential σ d a) :=
  LinearMap.exact_strandKoszulDifferential (ι_comp_mem_integerPiece_one σ)
    (sub_succ_add_one d (a + 1)) (sub_succ_add_one d a)
    (exact_baseChangeKoszulDifferential_ι_comp_of_leftInverse hr a)

/-- The augmentation `Symᵈ M ⊗ ⋀⁰ N → Symᵈ Q` of the strand of degree `d` induced by a linear map
`p : M → Q`. -/
def symmetricStrandAugmentation (N : Type*) [AddCommGroup N] [Module R N] (p : M →ₗ[R] Q) (d : ℤ) :
    integerPiece R M (d - (0 : ℕ)) ⊗[R] ⋀[R]^0 N →ₗ[R] integerPiece R Q d :=
  homogeneousProj (integerPiece R Q) d ∘ₗ symmetricKoszulAugmentation N p ∘ₗ
    (integerPiece R M (d - (0 : ℕ))).subtype.rTensor _

/-- The augmentation of a strand is the restriction of the augmentation of the whole complex. -/
theorem coe_symmetricStrandAugmentation (p : M →ₗ[R] Q) (d : ℤ)
    (x : integerPiece R M (d - (0 : ℕ)) ⊗[R] ⋀[R]^0 N) :
    (symmetricStrandAugmentation N p d x : SymmetricAlgebra R Q) =
      symmetricKoszulAugmentation N p ((integerPiece R M (d - (0 : ℕ))).subtype.rTensor _ x) := by
  suffices h : symmetricKoszulAugmentation N p
      ((integerPiece R M (d - (0 : ℕ))).subtype.rTensor _ x) ∈ integerPiece R Q d by
    rw [symmetricStrandAugmentation, LinearMap.comp_apply, LinearMap.comp_apply,
      homogeneousProj_apply_of_mem _ h]
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simpa only [map_add] using add_mem hx hy
  | tmul s x =>
    have hs : SymmetricAlgebra.map R p s ∈ integerPiece R Q d := by
      simpa only [Nat.cast_zero, sub_zero] using map_mem_integerPiece p s.property
    simpa using Submodule.smul_mem _ (exteriorPower.zeroEquiv R N x) hs

/-- The augmentation in degree `d` commutes with maps of presentations. -/
theorem symmetricStrandAugmentation_map {N' M' Q' : Type*} [AddCommGroup N'] [Module R N']
    [AddCommGroup M'] [Module R M'] [AddCommGroup Q'] [Module R Q'] {p : M →ₗ[R] Q}
    {p' : M' →ₗ[R] Q'} {f : M →ₗ[R] M'} {q : Q →ₗ[R] Q'} (g : N →ₗ[R] N')
    (h' : p' ∘ₗ f = q ∘ₗ p) (d : ℤ) (x : integerPiece R M (d - (0 : ℕ)) ⊗[R] ⋀[R]^0 N) :
    symmetricStrandAugmentation N' p' d
        (TensorProduct.map (integerPieceMap f (d - (0 : ℕ))) (exteriorPower.map 0 g) x) =
      integerPieceMap q d (symmetricStrandAugmentation N p d x) := by
  apply Subtype.ext
  simp only [coe_symmetricStrandAugmentation, coe_integerPieceMap,
    ← symmetricKoszulAugmentation_map g h']
  congr 1
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s y => simp

/-- The augmentation of a strand is surjective when `p` is. -/
theorem symmetricStrandAugmentation_surjective {p : M →ₗ[R] Q} (hp : Function.Surjective p)
    (d : ℤ) : Function.Surjective (symmetricStrandAugmentation N p d) := by
  rintro ⟨y, hy⟩
  obtain ⟨s, hs, rfl⟩ := exists_mem_integerPiece_map_eq hp hy
  refine ⟨⟨s, by rwa [Nat.cast_zero, sub_zero]⟩ ⊗ₜ (exteriorPower.zeroEquiv R N).symm 1,
    Subtype.ext ?_⟩
  rw [coe_symmetricStrandAugmentation, LinearMap.rTensor_tmul, symmetricKoszulAugmentation_tmul,
    LinearEquiv.apply_symm_apply, one_smul, Submodule.subtype_apply]

/-- The augmentation of a strand kills the image of the first differential when `p ∘ σ = 0`. -/
theorem symmetricStrandAugmentation_comp_symmetricStrandDifferential {σ : N →ₗ[R] M}
    {p : M →ₗ[R] Q} (hpσ : p ∘ₗ σ = 0) (d : ℤ) :
    symmetricStrandAugmentation N p d ∘ₗ symmetricStrandDifferential σ d 0 = 0 := by
  have h (n : N) : p (σ n) = 0 := LinearMap.congr_fun hpσ n
  have hK (x : SymmetricAlgebra R M ⊗[R] ⋀[R]^1 N) : symmetricKoszulAugmentation N p
      ((SymmetricAlgebra.ι R M ∘ₗ σ).baseChangeKoszulDifferential 0 x) = 0 := by
    induction x using TensorProduct.inductionOn_tmul_ιMulti with
    | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | tmul s v => simp [LinearMap.baseChangeKoszulDifferential_tmul_ιMulti, h]
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, coe_symmetricStrandAugmentation,
    rTensor_subtype_symmetricStrandDifferential, hK, LinearMap.zero_apply, ZeroMemClass.coe_zero]

/-- **Exactness of a strand at `Symᵈ M`**, for a right exact sequence `N → M → Q → 0`. -/
theorem exact_symmetricStrandDifferential_symmetricStrandAugmentation {σ : N →ₗ[R] M}
    {p : M →ₗ[R] Q} (hσp : Function.Exact σ p) (hp : Function.Surjective p) (d : ℤ) :
    Function.Exact (symmetricStrandDifferential σ d 0) (symmetricStrandAugmentation N p d) := by
  refine LinearMap.exact_of_comp_of_mem_range
    (symmetricStrandAugmentation_comp_symmetricStrandDifferential hσp.linearMap_comp_eq_zero d)
    fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := (exact_baseChangeKoszulDifferential_symmetricKoszulAugmentation hσp hp
    ((integerPiece R M (d - (0 : ℕ))).subtype.rTensor _ x)).1 (by
      rw [← coe_symmetricStrandAugmentation, hx, ZeroMemClass.coe_zero])
  refine ⟨(homogeneousProj (integerPiece R M) _).rTensor _ y, ?_⟩
  rw [symmetricStrandDifferential, LinearMap.strandKoszulDifferential_rTensor_homogeneousProj
    (ι_comp_mem_integerPiece_one σ) (sub_succ_add_one d 0), hy, ← LinearMap.rTensor_comp_apply,
    homogeneousProj_comp_subtype, LinearMap.rTensor_id, LinearMap.id_apply]

end Module

/-! ### The strand complexes -/

section Complex

open CategoryTheory

universe u v

variable {R : Type u} {N M Q : Type v} [CommRing R] [AddCommGroup N] [Module R N]
  [AddCommGroup M] [Module R M] [AddCommGroup Q] [Module R Q]

/-- The strand of degree `d` of the Koszul complex of a linear map `σ : N → M`, that is the complex
`⋯ → Symᵈ⁻² M ⊗ ⋀² N → Symᵈ⁻¹ M ⊗ N → Symᵈ M`. The body is exposed so the differential and the
components of chain maps can be stated directly as morphisms between these tensor products. -/
@[expose]
def symmetricStrandComplex (σ : N →ₗ[R] M) (d : ℤ) : ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun a ↦ ModuleCat.of R (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N))
    (fun a ↦ ModuleCat.ofHom (symmetricStrandDifferential σ d a))
    fun a ↦ ModuleCat.hom_ext (symmetricStrandDifferential_comp_symmetricStrandDifferential σ d a)

/-- The term in homological degree `a` is `Symᵈ⁻ᵃ M ⊗ ⋀ᵃ N`. -/
@[simp]
theorem symmetricStrandComplex_X (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ) :
    (symmetricStrandComplex σ d).X a = ModuleCat.of R (integerPiece R M (d - a) ⊗[R] ⋀[R]^a N) :=
  rfl

/-- The differentials of the strand complex are the strand differentials. -/
@[simp]
theorem symmetricStrandComplex_d (σ : N →ₗ[R] M) (d : ℤ) (a : ℕ) :
    (symmetricStrandComplex σ d).d (a + 1) a =
      ModuleCat.ofHom (symmetricStrandDifferential σ d a) := by
  simp [symmetricStrandComplex]

/-- The augmentation of the strand of degree `d`, as a chain map to `Symᵈ Q` in degree zero. -/
def symmetricStrandComplexAugmentation {σ : N →ₗ[R] M} {p : M →ₗ[R] Q} (hpσ : p ∘ₗ σ = 0) (d : ℤ) :
    symmetricStrandComplex σ d ⟶
      (ChainComplex.single₀ (ModuleCat.{max u v} R)).obj (ModuleCat.of R (integerPiece R Q d)) :=
  (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom (symmetricStrandAugmentation N p d), by
    rw [symmetricStrandComplex_d]
    exact ModuleCat.hom_ext (symmetricStrandAugmentation_comp_symmetricStrandDifferential hpσ d)⟩

/-- The degree-zero component of the augmentation is the augmentation on modules. -/
@[simp]
theorem symmetricStrandComplexAugmentation_f_zero {σ : N →ₗ[R] M} {p : M →ₗ[R] Q}
    (hpσ : p ∘ₗ σ = 0) (d : ℤ) :
    (symmetricStrandComplexAugmentation hpσ d).f 0 =
      ModuleCat.ofHom (symmetricStrandAugmentation N p d) := by
  rfl

/-- **The Koszul resolution of a symmetric power.** If `0 → N → M → Q → 0` is exact and split, with
`N` flat, then `Symᵈ⁻• M ⊗ ⋀• N` is a resolution of `Symᵈ Q`. -/
theorem quasiIso_symmetricStrandComplexAugmentation [Module.Flat R N] {σ : N →ₗ[R] M}
    {p : M →ₗ[R] Q} {r : M →ₗ[R] N} (hr : r ∘ₗ σ = LinearMap.id) (hσp : Function.Exact σ p)
    (hp : Function.Surjective p) (d : ℤ) :
    QuasiIso (symmetricStrandComplexAugmentation hσp.linearMap_comp_eq_zero d) := by
  let ε : (symmetricStrandComplex σ d).X 0 ⟶ ModuleCat.of R (integerPiece R Q d) :=
    ModuleCat.ofHom (symmetricStrandAugmentation N p d)
  have : Epi ε := (ModuleCat.epi_iff_surjective ε).2 (symmetricStrandAugmentation_surjective hp d)
  let D (a : ℕ) : (symmetricStrandComplex σ d).X (a + 1) ⟶ (symmetricStrandComplex σ d).X a :=
    ModuleCat.ofHom (symmetricStrandDifferential σ d a)
  have hd (a : ℕ) : D (a + 1) ≫ D a = 0 :=
    ModuleCat.hom_ext (symmetricStrandDifferential_comp_symmetricStrandDifferential σ d a)
  refine ChainComplex.quasiIso_toSingle₀Equiv_symm _ ε _ ?_ fun a ↦ ?_
  · have hε := symmetricStrandAugmentation_comp_symmetricStrandDifferential
      hσp.linearMap_comp_eq_zero d
    refine ChainComplex.of_exact_d_one_zero _ D hd _ (ModuleCat.hom_ext hε) ?_
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact exact_symmetricStrandDifferential_symmetricStrandAugmentation hσp hp d
  · refine ChainComplex.of_exactAt_succ _ D hd _ ?_
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact exact_symmetricStrandDifferential hr d a

namespace symmetricStrandComplex

variable {N' M' N'' M'' : Type v} [AddCommGroup N'] [Module R N'] [AddCommGroup M'] [Module R M']
  [AddCommGroup N''] [Module R N''] [AddCommGroup M''] [Module R M'']
  {σ : N →ₗ[R] M} {σ' : N' →ₗ[R] M'} {σ'' : N'' →ₗ[R] M''}

/-- A square of linear maps with `f ∘ σ = σ' ∘ g` induces a chain map on each strand. -/
def map (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : f ∘ₗ σ = σ' ∘ₗ g) (d : ℤ) :
    symmetricStrandComplex σ d ⟶ symmetricStrandComplex σ' d :=
  ChainComplex.ofHom (fun a ↦ ModuleCat.ofHom
    (TensorProduct.map (integerPieceMap f (d - a)) (exteriorPower.map a g))) fun a ↦ by
      rw [symmetricStrandComplex_d, symmetricStrandComplex_d]
      have hι : (SymmetricAlgebra.map R f).toLinearMap ∘ₗ (SymmetricAlgebra.ι R M ∘ₗ σ) =
          (SymmetricAlgebra.ι R M' ∘ₗ σ') ∘ₗ g := by
        rw [← LinearMap.comp_assoc, SymmetricAlgebra.map_comp_ι, LinearMap.comp_assoc, h,
          LinearMap.comp_assoc]
      rw [integerPieceMap_eq_restrict, integerPieceMap_eq_restrict]
      refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
      exact LinearMap.strandKoszulDifferential_map
        (𝒜 := integerPiece R M) (ℬ := integerPiece R M') hι (fun _ _ ↦ map_mem_integerPiece f)
        (ι_comp_mem_integerPiece_one σ) (ι_comp_mem_integerPiece_one σ') (sub_succ_add_one d a) a x

/-- In degree `a`, the induced chain map is `Symᵈ⁻ᵃ f ⊗ ⋀ᵃ g`. -/
@[simp]
theorem map_f (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : f ∘ₗ σ = σ' ∘ₗ g) (d : ℤ) (a : ℕ) :
    (map f g h d).f a =
      ModuleCat.ofHom (TensorProduct.map (integerPieceMap f (d - a)) (exteriorPower.map a g)) := by
  rfl

/-- The identity square induces the identity of each strand. -/
@[simp]
theorem map_id (σ : N →ₗ[R] M) (d : ℤ) :
    map (σ := σ) (σ' := σ) LinearMap.id LinearMap.id (by simp) d =
      𝟙 (symmetricStrandComplex σ d) := by
  ext a : 1
  rw [map_f, integerPieceMap_id, exteriorPower.map_id, TensorProduct.map_id,
    HomologicalComplex.id_f]
  exact ModuleCat.ofHom_id

/-- The map induced by a composite of commuting squares is the composite of the chain maps. -/
@[reassoc]
theorem map_comp (f : M →ₗ[R] M') (g : N →ₗ[R] N') (h : f ∘ₗ σ = σ' ∘ₗ g)
    (f' : M' →ₗ[R] M'') (g' : N' →ₗ[R] N'') (h' : f' ∘ₗ σ' = σ'' ∘ₗ g') (d : ℤ) :
    map (σ := σ) (σ' := σ'') (f' ∘ₗ f) (g' ∘ₗ g)
        (by rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]) d =
      map f g h d ≫ map f' g' h' d := by
  ext a : 1
  simp only [HomologicalComplex.comp_f, map_f, integerPieceMap_comp, exteriorPower.map_comp,
    TensorProduct.map_comp]
  exact ModuleCat.ofHom_comp (R := R) (M := integerPiece R M (d - a) ⊗[R] ⋀[R]^a N)
    (N := integerPiece R M' (d - a) ⊗[R] ⋀[R]^a N')
    (O := integerPiece R M'' (d - a) ⊗[R] ⋀[R]^a N'') _ _

/-- A map of sequences `N → M → Q` induces a commuting square of augmented strands. -/
@[reassoc]
theorem map_augmentation {Q' : Type v} [AddCommGroup Q'] [Module R Q'] {p : M →ₗ[R] Q}
    {p' : M' →ₗ[R] Q'} (f : M →ₗ[R] M') (g : N →ₗ[R] N') (q : Q →ₗ[R] Q')
    (h : f ∘ₗ σ = σ' ∘ₗ g) (h' : p' ∘ₗ f = q ∘ₗ p) (hp : p ∘ₗ σ = 0) (hp' : p' ∘ₗ σ' = 0)
    (d : ℤ) :
    map f g h d ≫ symmetricStrandComplexAugmentation hp' d =
      symmetricStrandComplexAugmentation hp d ≫
        (ChainComplex.single₀ (ModuleCat.{max u v} R)).map
          (ModuleCat.ofHom (integerPieceMap q d)) := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [HomologicalComplex.comp_f, map_f, symmetricStrandComplexAugmentation_f_zero,
    ChainComplex.single₀_map_f_zero]
  exact ModuleCat.hom_ext (LinearMap.ext (symmetricStrandAugmentation_map g h' d))

end symmetricStrandComplex

end Complex

end TauCeti
