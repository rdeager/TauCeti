/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.DegreewiseSplit
public import Mathlib.Algebra.Homology.TotalComplex
public import TauCeti.Algebra.Homology.DerivedCategory.Tower
import TauCeti.Algebra.Homology.TotalComplex.LowestColumn

/-!
# Resolving the columns of a double complex

Let `K` be a double complex in an abelian category with finitely many nonzero columns, in the
positions `-p` for `0 ≤ p < r`, and let `G p ⟶ K.X (-p)` be quasi-isomorphisms from K-projective
complexes. The total complex of `K` is then isomorphic in the derived category to a complex with
terms `⨁ p, (G p).X (n + p)` and block triangular differential. Its diagonal blocks are the
differentials of the shifts `(G p)⟦p⟧`, that is `(-1) ^ p` times those of `G p`. The remaining
blocks go from `(G p)⟦p⟧` to `(G q)⟦q⟧` for `q < p`. For `p = q + 1` the block is a chain map
`G p ⟶ G q` that represents the horizontal differential of `K` between the two columns.

For example, consider a finite complex of quasi-coherent sheaves on a separated scheme with a
finite affine cover. Its Čech double complex `K` has finitely many columns, each computing the
cohomology of one term. If these cohomology modules are projective over the base ring, one can
take `G p` to be the cohomology of the term in position `-p` with zero differential.

## Main results

* `HomologicalComplex₂.exists_triangularDecomposition_total`: the total complex of a double complex
  with resolved columns.

## References

* I. M. Gelfand, M. M. Kapranov and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994, Chapter 2, Theorem 5.5 and its proof.
-/

public section

open CategoryTheory Limits Pretriangulated HomologicalComplex CochainComplex DerivedCategory

universe w

namespace HomologicalComplex₂

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A square of chain maps commutes in the derived category if its shift by `b' + 1` is given there
by maps `z` and `h` that agree up to a comparison map `ε`. -/
private lemma Q_map_comp_eq_of_shift {b' b : ℤ} (hb : b' + 1 = b)
    {A B X Y F Z : CochainComplex C ℤ} {φ : A ⟶ B} {d : X ⟶ Y} {sA : A ⟶ X} {sB : B ⟶ Y}
    {z : A⟦b⟧ ⟶ F⟦(1 : ℤ)⟧} {w : F ⟶ B⟦b'⟧} {h : X⟦b⟧ ⟶ Z⟦(1 : ℤ)⟧} {v : Z ⟶ Y⟦b'⟧}
    (ε : Q.obj F ⟶ Q.obj Z)
    (hφ : φ⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' 1 b hb).hom.app B = z ≫ w⟦(1 : ℤ)⟧')
    (hd : h ≫ v⟦(1 : ℤ)⟧' = d⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' 1 b hb).hom.app Y)
    (hw : Q.map (w ≫ sB⟦b'⟧') = ε ≫ Q.map v)
    (hz : Q.map z ≫ (Q.commShiftIso (1 : ℤ)).hom.app F ≫ ε⟦(1 : ℤ)⟧' =
      Q.map (sA⟦b⟧' ≫ h) ≫ (Q.commShiftIso (1 : ℤ)).hom.app Z) :
    Q.map (φ ≫ sB) = Q.map (sA ≫ d) := by
  let β := CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b' 1 b hb
  have h₁ : (φ ≫ sB)⟦b⟧' ≫ β.hom.app Y = z ≫ (w ≫ sB⟦b'⟧')⟦(1 : ℤ)⟧' := by
    rw [Functor.map_comp, Category.assoc, β.hom.naturality, reassoc_of% hφ, Functor.map_comp]
    rfl
  have h₂ : (sA ≫ d)⟦b⟧' ≫ β.hom.app Y = (sA⟦b⟧' ≫ h) ≫ v⟦(1 : ℤ)⟧' := by
    rw [Functor.map_comp, Category.assoc, Category.assoc, hd]
  have h₃ : Q.map ((φ ≫ sB)⟦b⟧') = Q.map ((sA ≫ d)⟦b⟧') := by
    -- Compare maps into the iterated shift, then move the last shift past `Q`.
    rw [← cancel_mono (Q.map (β.hom.app Y))]
    simp only [← Functor.map_comp, h₁, h₂]
    rw [← cancel_mono ((Q.commShiftIso (1 : ℤ)).hom.app _), Q.map_comp z, Q.map_comp (_ ≫ h)]
    simp only [Category.assoc, Functor.commShiftIso_hom_naturality, hw]
    rw [Functor.map_comp, ← reassoc_of% hz]
  apply (CategoryTheory.shiftFunctor (DerivedCategory C) b).map_injective
  rw [← cancel_epi ((Q.commShiftIso b).hom.app _), ← Functor.commShiftIso_hom_naturality,
    ← Functor.commShiftIso_hom_naturality, h₃]

omit [HasDerivedCategory.{w} C] in
/-- A map `z` from the shift of `A` by `b' + 1` followed by the shift of a map `w` to the shift of
`B` by `b'` comes from a chain map `A ⟶ B`. -/
private lemma exists_shift_map_eq {b' b : ℤ} (hb : b' + 1 = b) {A B F : CochainComplex C ℤ}
    (z : A⟦b⟧ ⟶ F⟦(1 : ℤ)⟧) (w : F ⟶ B⟦b'⟧) :
    ∃ φ : A ⟶ B, φ⟦b⟧' ≫ (CategoryTheory.shiftFunctorAdd' _ b' 1 b hb).hom.app B = z ≫ w⟦(1 : ℤ)⟧' ∧
      ∀ n, z.f n ≫ (F.shiftFunctorObjXIso 1 n (n + 1) rfl).hom ≫ w.f (n + 1) =
        φ.f (n + b) ≫ (B.XIsoOfEq (by lia)).hom := by
  let β := CategoryTheory.shiftFunctorAdd' (CochainComplex C ℤ) b' 1 b hb
  obtain ⟨φ, hφ⟩ := (CategoryTheory.shiftFunctor (CochainComplex C ℤ) b).map_surjective
    (z ≫ w⟦(1 : ℤ)⟧' ≫ β.inv.app B)
  refine ⟨φ, by simp [hφ, β], fun n ↦ ?_⟩
  have h : φ.f (n + b) = z.f n ≫ w.f (n + 1) ≫ (β.inv.app B).f n := congr(($hφ).f n)
  rw [h]
  simp [β, shiftFunctorAdd'_inv_app_f', shiftFunctorObjXIso]

/-- Attaching the lowest column. If `F` represents the total complex of the other columns and `G` is
a K-projective resolution of the lowest column, an extension of the shift of `G` by `F` represents
the total complex. -/
private lemma exists_iso_Q_obj_total (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (.up ℤ))
    [K.HasTotal (.up ℤ)] (b : ℤ) (hK : ∀ p, p < -b → IsZero (K.X p))
    [(K.upperColumns b).HasTotal (.up ℤ)] {F G : CochainComplex C ℤ} [G.IsKProjective]
    (s : G ⟶ K.X (-b)) [QuasiIso s] (e : Q.obj F ≅ Q.obj ((K.upperColumns b).total (.up ℤ))) :
    ∃ (z : G⟦b⟧ ⟶ F⟦(1 : ℤ)⟧) (a : Q.obj (mappingCocone z) ≅ Q.obj (K.total (.up ℤ))),
      Q.map z ≫ (Q.commShiftIso (1 : ℤ)).hom.app F ≫ e.hom⟦(1 : ℤ)⟧' =
          Q.map (s⟦b⟧' ≫ homOfDegreewiseSplit _ (K.lowestColumnSplitting b hK)) ≫
            (Q.commShiftIso (1 : ℤ)).hom.app _ ∧
        a.hom ≫ Q.map (K.totalToColumn b hK) = Q.map (mappingCocone.fst z ≫ s⟦b⟧') := by
  let S := K.lowestColumnShortComplex b hK
  let σ := K.lowestColumnSplitting b hK
  let c : Q.obj (G⟦b⟧) ≅ Q.obj S.X₃ := asIso (Q.map (s⟦b⟧'))
  have hS : Triangle.mk (Q.map S.f) (Q.map S.g ≫ c.inv)
      (c.hom ≫ Q.map (homOfDegreewiseSplit S σ) ≫ (Q.commShiftIso (1 : ℤ)).hom.app S.X₁) ∈
        distTriang _ :=
    isomorphic_distinguished _
      (DerivedCategory.mapTriangle_triangleOfDegreewiseSplit_distinguished S σ) _
      (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) c (by simp) (by simp) (by simp))
  obtain ⟨z, a, hz, ha⟩ := exists_iso_Q_obj_mappingCocone e hS
  refine ⟨z, a, hz.trans ?_, ?_⟩
  · rw [Functor.map_comp, Category.assoc]
    rfl
  · rw [Functor.map_comp, ← ha, Category.assoc, Category.assoc]
    exact congr(a.hom ≫ $(by simp [c, S]))

/-- The case of one column in `exists_triangularDecomposition_total_succ`: the projection to the
lowest column is an isomorphism in the derived category. -/
private lemma isIso_Q_map_totalToColumn_zero
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p < -((0 : ℕ) : ℤ) → IsZero (K.X p))
    (hK' : ∀ p : ℤ, 0 < p → IsZero (K.X p)) : IsIso (Q.map (K.totalToColumn _ hK)) := by
  have hL (p : ℤ) : IsZero ((K.upperColumns ((0 : ℕ) : ℤ)).X p) :=
    isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero K _ 0 (fun q hq ↦ hK' q (by lia)) (by lia)
  have : (K.upperColumns ((0 : ℕ) : ℤ)).HasTotal (ComplexShape.up ℤ) :=
    hasTotal_of_isZero_X _ 0 0 fun p _ ↦ hL p
  have hT := DerivedCategory.mapTriangle_triangleOfDegreewiseSplit_distinguished _
    (K.lowestColumnSplitting _ hK)
  have hL' : IsZero ((K.upperColumns ((0 : ℕ) : ℤ)).total (ComplexShape.up ℤ)) := by
    refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
    exact total.hom_ext _ fun p q _ ↦ ((eval C _ q).map_isZero (hL p)).eq_of_src _ _
  exact (Triangle.isZero₁_iff_isIso₂ _ hT).1 (Q.map_isZero hL')

/-- The induction for `exists_triangularDecomposition_total`. The chain map `w` is the projection to
the lowest column, which is compared with that of `K`. -/
private theorem exists_triangularDecomposition_total_succ {r : ℕ}
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p < -r → IsZero (K.X p))
    (hK' : ∀ p : ℤ, 0 < p → IsZero (K.X p))
    (G : Fin (r + 1) → CochainComplex C ℤ) [∀ p, (G p).IsKProjective]
    (s : ∀ p : Fin (r + 1), G p ⟶ K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ)
      (T : TriangularDecomposition F fun p : Fin (r + 1) ↦ (G p)⟦((p : ℕ) : ℤ)⟧)
      (e : Q.obj F ≅ Q.obj (K.total (ComplexShape.up ℤ)))
      (w : F ⟶ (G (Fin.last r))⟦(r : ℤ)⟧),
      (∀ n, w.f n = T.proj (Fin.last r) n) ∧
      e.hom ≫ Q.map (K.totalToColumn r hK) = Q.map (w ≫ (s (Fin.last r))⟦(r : ℤ)⟧') ∧
      ∀ p : Fin r, ∃ φ : G p.succ ⟶ G p.castSucc,
        Q.map (φ ≫ s p.castSucc) =
          Q.map (s p.succ ≫ K.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ))) ∧
        ∀ n, T.inc p.succ n ≫ F.d n (n + 1) ≫ T.proj p.castSucc (n + 1) =
          φ.f (n + ((p.succ : ℕ) : ℤ)) ≫ ((G p.castSucc).XIsoOfEq (by simp; lia)).hom := by
  -- Split off the lowest column and attach its resolution to that of the other columns.
  induction r generalizing K with
  | zero =>
    have := isIso_Q_map_totalToColumn_zero K hK hK'
    have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
    let G' (p : Fin (0 + 1)) := (G p)⟦((p : ℕ) : ℤ)⟧
    let c : Q.obj (G' 0) ≅ Q.obj ((K.X (-((0 : ℕ) : ℤ)))⟦((0 : ℕ) : ℤ)⟧) :=
      asIso (Q.map ((s 0)⟦((0 : ℕ) : ℤ)⟧'))
    exact ⟨_, .single G' 0, c ≪≫ (asIso (Q.map (K.totalToColumn _ hK))).symm, 𝟙 _,
      fun n ↦ (TriangularDecomposition.single_proj_self G' 0 n).symm, by simp [c, G'],
      fun p ↦ p.elim0⟩
  | succ r ih =>
    let L := K.upperColumns ((r + 1 : ℕ) : ℤ)
    let ι : L ⟶ K := K.upperColumnsι ((r + 1 : ℕ) : ℤ)
    have hL (p : ℤ) (hp : p < -r) : IsZero (L.X p) := K.isZero_upperColumns_X _ (by lia)
    have hL' (p : ℤ) (hp : 0 < p) : IsZero (L.X p) :=
      isZero_stupidTrunc_embeddingUpIntGE_X_of_isZero K _ 0 (fun q hq ↦ hK' q (by lia)) (by lia)
    have : L.HasTotal (ComplexShape.up ℤ) := hasTotal_of_isZero_X L (-r) 0 fun p hp ↦ by
      obtain hp | hp : p < -r ∨ 0 < p := by lia
      exacts [hL p hp, hL' p hp]
    have hι (p : Fin (r + 1)) : IsIso (ι.f (-((p : ℕ) : ℤ))) :=
      K.isIso_ιStupidTrunc_f _ (i := (r - p : ℕ)) (by simp; lia)
    obtain ⟨F, T, e, w, hw, he, hT⟩ := ih L hL hL' (fun p ↦ G p.castSucc)
      fun p ↦ s p.castSucc ≫ inv (ι.f (-((p : ℕ) : ℤ)))
    obtain ⟨z, a, hz, ha⟩ := exists_iso_Q_obj_total K _ hK (s (Fin.last (r + 1))) e
    let G' (p : Fin (r + 2)) := (G p)⟦((p : ℕ) : ℤ)⟧
    refine ⟨mappingCocone z, triangularDecompositionMappingCocone (G := G') z T, a,
      mappingCocone.fst z, fun n ↦ ?_, ha, fun p ↦ ?_⟩
    · exact (triangularDecompositionMappingCocone_proj_last (G := G') z T n).symm
    cases p using Fin.lastCases with
    | last =>
      obtain ⟨φ, hφ, hφ'⟩ := exists_shift_map_eq (b' := r) (b := ((r + 1 : ℕ) : ℤ)) (by simp) z w
      have hw' : Q.map (w ≫ (s (Fin.last r).castSucc)⟦(r : ℤ)⟧') =
          e.hom ≫ Q.map (L.totalToColumn r hL ≫ (ι.f (-(r : ℤ)))⟦(r : ℤ)⟧') := by
        rw [Functor.map_comp Q (L.totalToColumn r hL), reassoc_of% he, ← Functor.map_comp,
          Category.assoc, ← Functor.map_comp]
        simp
      refine ⟨φ, Q_map_comp_eq_of_shift (by simp) e.hom hφ
        (K.homOfDegreewiseSplit_lowestColumn _ hK (b' := r) (by simp) hL) hw' hz, fun n ↦ ?_⟩
      refine (triangularDecompositionMappingCocone_inc_last_d_proj_castSucc (G := G') z T
        (Fin.last r) n).trans ?_
      exact hw (n + 1) ▸ hφ' n
    | cast p =>
      obtain ⟨φ, hφ, hφ'⟩ := hT p
      have hd : inv (ι.f (-((p.succ : ℕ) : ℤ))) ≫
          L.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ)) ≫ ι.f (-((p.castSucc : ℕ) : ℤ)) =
            K.d (-((p.succ : ℕ) : ℤ)) (-((p.castSucc : ℕ) : ℤ)) := by simp [ι.comm]
      have := congr($hφ ≫ Q.map (ι.f (-((p.castSucc : ℕ) : ℤ))))
      simp only [← Functor.map_comp, Category.assoc, IsIso.inv_hom_id, Category.comp_id, hd] at this
      exact ⟨φ, this, fun n ↦ (triangularDecompositionMappingCocone_inc_castSucc_d_proj_castSucc
        (G := G') z T p.succ p.castSucc n (n + 1)).trans (hφ' n)⟩

/-- **Resolving the columns of a double complex.** Let `K` be a double complex whose columns vanish
outside the positions `-p` for `0 ≤ p < r`, and let `s p : G p ⟶ K.X (-p)` be quasi-isomorphisms
from K-projective complexes. Then the total complex of `K` is isomorphic in the derived category to
a complex with block triangular differential and pieces the shifts `(G p)⟦p⟧`. For `p = q + 1` the
block from `(G p)⟦p⟧` to `(G q)⟦q⟧` is given by a chain map `φ : G p ⟶ G q`, which represents the
horizontal differential `K.X (-p) ⟶ K.X (-q)` in the derived category. -/
theorem exists_triangularDecomposition_total {r : ℕ}
    (K : HomologicalComplex₂ C (ComplexShape.up ℤ) (ComplexShape.up ℤ))
    [K.HasTotal (ComplexShape.up ℤ)] (hK : ∀ p : ℤ, p ≤ -r ∨ 0 < p → IsZero (K.X p))
    (G : Fin r → CochainComplex C ℤ) [∀ p, (G p).IsKProjective]
    (s : ∀ p : Fin r, G p ⟶ K.X (-((p : ℕ) : ℤ))) [∀ p, QuasiIso (s p)] :
    ∃ (F : CochainComplex C ℤ)
      (T : TriangularDecomposition F fun p : Fin r ↦ (G p)⟦((p : ℕ) : ℤ)⟧),
      Nonempty (Q.obj F ≅ Q.obj (K.total (ComplexShape.up ℤ))) ∧
      ∀ (p q : Fin r) (h : (p : ℕ) = q + 1), ∃ φ : G p ⟶ G q,
        Q.map (φ ≫ s q) = Q.map (s p ≫ K.d (-((p : ℕ) : ℤ)) (-((q : ℕ) : ℤ))) ∧
        ∀ n, T.inc p n ≫ F.d n (n + 1) ≫ T.proj q (n + 1) =
          φ.f (n + ((p : ℕ) : ℤ)) ≫ ((G q).XIsoOfEq (by lia)).hom := by
  cases r with
  | zero =>
    obtain ⟨F, hF⟩ := HasZeroObject.zero (C := CochainComplex C ℤ)
    have hT : IsZero (K.total (ComplexShape.up ℤ)) := by
      refine (IsZero.iff_id_eq_zero _).2 (HomologicalComplex.hom_ext _ _ fun n ↦ ?_)
      exact total.hom_ext _ fun p q _ ↦
        ((eval C _ q).map_isZero (hK p (by lia))).eq_of_src _ _
    exact ⟨F, .ofIsEmpty hF _, ⟨(Q.map_isZero hF).iso (Q.map_isZero hT)⟩, fun p ↦ p.elim0⟩
  | succ r =>
    obtain ⟨F, T, e, w, -, -, hT⟩ := exists_triangularDecomposition_total_succ K
      (fun p hp ↦ hK p (by lia)) (fun p hp ↦ hK p (.inr hp)) G s
    refine ⟨F, T, ⟨e⟩, fun p q h ↦ ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j : Fin r, j.castSucc = q := ⟨⟨q, by lia⟩, rfl⟩
    obtain rfl : p = j.succ := Fin.ext h
    exact hT j

end HomologicalComplex₂
