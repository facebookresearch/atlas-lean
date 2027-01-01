/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.QuasicategoricalModels
public import MathlibExt.AlgebraicTopology.NativeQuasicategoryFunctors
import MathlibExt.AlgebraicTopology.Quasicategory.SpecialOuterHorn
import Mathlib.AlgebraicTopology.Quasicategory.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# The core of a quasicategory

`quasicategory_core_kan` proves that the subcomplex of equivalence edges is Kan.
-/

@[expose] public section

namespace WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted

open CategoryTheory
open MathlibExt.AlgebraicTopology.QuasicategoricalModels

universe u v w

section Helpers

open Limits SSet Opposite
open scoped Simplicial

variable {X : SSet.{u}} {n : ℕ}

-- Natural indices make it possible to shift an entire family of faces at once.
private def d (X : SSet) {n : ℕ} (i : ℕ) (x : X _⦋n + 1⦌) : X _⦋n⦌ :=
  X.δ (if h : i < n + 2 then ⟨i, h⟩ else 0) x

private lemma df (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    d X i.val x = X.δ i x := by simp [d, i.isLt]

private lemma dd (x : X _⦋n + 2⦌) {i j : ℕ} (h : i ≤ j) (hj : j ≤ n + 1) :
    d X i (d X (j + 1) x) = d X j (d X i x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega), dite_eq_left (show i < n + 3 by omega),
    dite_eq_left (show j < n + 2 by omega), dite_eq_left (show j + 1 < n + 3 by omega)]
  exact X.δ_comp_δ_apply (i := ⟨i, by omega⟩) (j := ⟨j, by omega⟩) h x

private def Compatible (X : SSet) {n : ℕ} (k : ℕ) (f : ℕ → X _⦋n + 1⦌) :=
  ∀ i j : ℕ, i ≤ j → j ≤ n + 1 → i ≠ k → j + 1 ≠ k →
    d X i (f (j + 1)) = d X j (f i)

private def Fill (X : SSet) (n k : ℕ) :=
  ∀ f : ℕ → X _⦋n + 1⦌, Compatible X k f →
    ∃ x : X _⦋n + 2⦌, ∀ i : ℕ, i ≤ n + 2 → i ≠ k → d X i x = f i

private def Inner (X : SSet) := ∀ n k, 0 < k → k < n + 2 → Fill X n k

private lemma inner [Quasicategory X] : Inner X := by
  intro n k hk hkn f hf
  let l : Fin (n + 3) := ⟨k, by omega⟩
  let g := fun (i : Fin (n + 3)) (_ : i ≠ l) => yonedaEquiv.symm (f i.val)
  have hg : horn.IsCompatible g := by
    rw [horn.isCompatible_iff]
    intro i j hi hj hij
    obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
    obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
    simp only [g, Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.δ_comp_yonedaEquiv_symm]
    congr 1
    change i.val < j.val + 1 at hij
    have e := hf i.val j.val (by omega) (by omega)
      (fun h => hi (Fin.ext h)) (fun h => hj (Fin.ext h))
    rw [df, df] at e
    exact e.symm
  obtain ⟨a, ha⟩ := hg.exists_desc
  obtain ⟨b, rfl⟩ := Quasicategory.hornFilling (i := l) hk hkn a
  refine ⟨yonedaEquiv b, fun i hi h => ?_⟩
  let j : Fin (n + 3) := ⟨i, by omega⟩
  have e := ha j (fun he => h (congrArg Fin.val he))
  rw [← Category.assoc, horn.ι_ι] at e
  change d X j.val _ = _
  rw [df, ← stdSimplex.yonedaEquiv_δ_comp, e]
  exact Equiv.apply_symm_apply _ _

private lemma ds00 (x : X _⦋n⦌) : d X 0 (X.σ 0 x) = x :=
  X.δ_comp_σ_self_apply 0 x

private lemma ds10 (x : X _⦋n⦌) : d X 1 (X.σ 0 x) = x :=
  X.δ_comp_σ_succ_apply 0 x

/-- If every compatible family of `(n + 1)`-simplices of `X`, indexed by the faces `i ≠ k` of
`Δ[n + 2]`, has a filler, then every compatible family `f` of maps `Δ[n + 1] ⟶ X` indexed by the
same faces consists of the restrictions of a map `Δ[n + 2] ⟶ X`. -/
private lemma fillHom {k : Fin (n + 3)} (h : Fill X n k.val)
    (f : ∀ i : Fin (n + 3), i ≠ k → (Δ[n + 1] ⟶ X)) (hf : horn.IsCompatible f) :
    ∃ φ : Δ[n + 2] ⟶ X, ∀ i (hi : i ≠ k), stdSimplex.δ i ≫ φ = f i hi := by
  obtain ⟨l, hl⟩ : ∃ l, l ≠ k := exists_ne k
  let g := fun i : ℕ => if hi : i < n + 3 ∧ i ≠ k.val then
      yonedaEquiv (f ⟨i, hi.1⟩ (fun eq => hi.2 (congrArg Fin.val eq)))
    else yonedaEquiv (f l hl)
  have ge (i : Fin (n + 3)) (hi : i ≠ k) : g i.val = yonedaEquiv (f i hi) := by
    simp [g, i.isLt, show i.val ≠ k.val from fun eq => hi (Fin.ext eq)]
  obtain ⟨x, hx⟩ := h g (by
    intro i j hij hj hi hk
    let a : Fin (n + 2) := ⟨i, by omega⟩
    let b : Fin (n + 2) := ⟨j, by omega⟩
    have ha : a.castSucc ≠ k := fun eq => hi (congrArg Fin.val eq)
    have hb : b.succ ≠ k := fun eq => hk (congrArg Fin.val eq)
    have eq := congrArg yonedaEquiv (hf.δ_pred_comp a.castSucc b.succ ha hb
      (Fin.castSucc_lt_succ_iff.mpr hij))
    rw [Fin.pred_succ, Fin.castPred_castSucc, stdSimplex.yonedaEquiv_δ_comp,
      stdSimplex.yonedaEquiv_δ_comp] at eq
    change d X a.val (g b.succ.val) = d X b.val (g a.castSucc.val)
    rw [ge _ ha, ge _ hb, df, df]
    exact eq.symm)
  refine ⟨yonedaEquiv.symm x, fun i hi => ?_⟩
  have eq := hx i.val (by omega) (fun eq => hi (Fin.ext eq))
  rw [df, ge i hi] at eq
  rw [stdSimplex.δ_comp_yonedaEquiv_symm, eq, Equiv.symm_apply_apply]

/-- If every compatible family of faces of an inner horn in `X` has a filler, then `X` is a
quasicategory. -/
private lemma quasi (h : Inner X) : Quasicategory X where
  hornFilling' n k f hk hkn := by
    obtain ⟨φ, hφ⟩ := fillHom (h n k.val hk hkn) _ (horn.IsCompatible.of_hom f)
    exact ⟨φ, horn.hom_ext' fun i hi => by rw [horn.ι_ι_assoc, hφ]⟩

private lemma leftFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) (n : ℕ) :
    Fill X n 0 := by
  intro f hf
  have := quasi h
  have : Quasicategory (⊤_ SSet.{u}) :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).mpr ⟨innerFibrations.id_mem _⟩
  obtain ⟨x, hx, -⟩ := exists_outerHorn_lift n (terminal.from X) (fun i _ => f i.val)
    ((terminal.from X).app _ (X.σ 0 (f 1))) (by
      intro i j hi hj hij
      obtain ⟨i, rfl⟩ := i.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hij)
      obtain ⟨j, rfl⟩ := j.eq_succ_of_ne_zero (Fin.ne_zero_of_lt hij)
      rw [Fin.pred_succ, Fin.castPred_castSucc, ← df, ← df]
      exact (hf i.val j.val (Nat.le_of_lt_succ hij) (by omega)
        (fun h => hi (Fin.ext h)) (by omega)).symm)
    (fun _ _ => yonedaEquiv.symm.injective (Subsingleton.elim _ _)) (e _)
  exact ⟨x, fun i hi hk => (df ⟨i, by omega⟩ x).trans
    (hx ⟨i, by omega⟩ (fun h => hk (congrArg Fin.val h)))⟩

private lemma opFace (i : ℕ) (hi : i ≤ n + 1) (x : X.op _⦋n + 1⦌) :
    opObjEquiv (d X.op i x) = d X (n + 1 - i) (opObjEquiv x) := by
  simp only [d, dite_eq_left (show i < n + 2 by omega),
    dite_eq_left (show n + 1 - i < n + 2 by omega), op_δ, Equiv.apply_symm_apply]
  have eq : (⟨i, by omega⟩ : Fin (n + 2)).rev = ⟨n + 1 - i, by omega⟩ := by
    ext
    simp [Fin.rev]
  rw [eq]

private lemma opInv (e : ∀ x, IsEquivalenceEdge X x) (x : X.op _⦋1⦌) :
    IsEquivalenceEdge X.op x := by
  obtain ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩ := e (opObjEquiv x)
  refine ⟨opObjEquiv.symm g, opObjEquiv.symm b, opObjEquiv.symm a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply opObjEquiv.injective
    simp only [op_δ, op_σ, Equiv.apply_symm_apply]
  exacts [b0, b2, b1, a0, a2, a1]

private lemma opInner (h : Inner X) : Inner X.op := by
  intro n k hk hkn f hf
  obtain ⟨x, hx⟩ := h n (n + 2 - k) (by omega) (by omega)
    (fun i => opObjEquiv (f (n + 2 - i))) (by
      intro i j hij hj hi hk'
      have eq := congrArg opObjEquiv
        (hf (n + 1 - j) (n + 1 - i) (by omega) (by omega) (by omega) (by omega))
      rw [opFace _ (by omega), opFace _ (by omega),
        show n + 1 - (n + 1 - j) = j by omega, show n + 1 - (n + 1 - i) = i by omega,
        show n + 1 - i + 1 = n + 2 - i by omega,
        show n + 1 - j = n + 2 - (j + 1) by omega] at eq
      exact eq.symm)
  refine ⟨opObjEquiv.symm x, fun i hi hik => opObjEquiv.injective ?_⟩
  rw [opFace _ hi, Equiv.apply_symm_apply, hx _ (by omega) (by omega),
    show n + 2 - (n + 2 - i) = i by omega]

private lemma allFill (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x)
    (n k : ℕ) (hk : k ≤ n + 2) : Fill X n k := by
  obtain rfl | hk' | rfl : k = 0 ∨ 0 < k ∧ k < n + 2 ∨ k = n + 2 := by omega
  · exact leftFill h e n
  · exact h n k hk'.1 hk'.2
  intro f hf
  obtain ⟨x, hx⟩ := leftFill (opInner h) (opInv e) n
    (fun i => opObjEquiv.symm (f (n + 2 - i))) (by
      intro i j hij hj hi hk'
      apply opObjEquiv.injective
      rw [opFace _ (by omega), opFace _ (by omega), Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, show n + 2 - i = n + 1 - i + 1 by omega,
        show n + 2 - (j + 1) = n + 1 - j by omega]
      exact (hf _ _ (by omega) (by omega) (by omega) (by omega)).symm)
  refine ⟨opObjEquiv x, fun i hi hik => ?_⟩
  have eq := congrArg opObjEquiv (hx (n + 2 - i) (by omega) (by omega))
  rw [opFace _ (by omega), Equiv.apply_symm_apply,
    show n + 2 - (n + 2 - i) = i by omega] at eq
  exact eq

private lemma kan (h : Inner X) (e : ∀ x, IsEquivalenceEdge X x) : KanComplex X := by
  rw [KanComplex.iff]
  intro n k f hf
  cases n with
  | zero =>
    fin_cases k
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 1 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · contradiction
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      exact (congrArg yonedaEquiv.symm (ds10 _)).trans (Equiv.symm_apply_apply _ _)
    · refine ⟨yonedaEquiv.symm (X.σ 0 (yonedaEquiv (f 0 (by decide)))), ?_⟩
      intro i hi
      fin_cases i
      · rw [stdSimplex.δ_comp_yonedaEquiv_symm]
        exact (congrArg yonedaEquiv.symm (ds00 _)).trans (Equiv.symm_apply_apply _ _)
      · contradiction
  | succ n => exact fillHom (allFill h e n k.val (by omega)) f hf

private lemma invData {x y : X _⦋0⦌} (f : Edge x y) :
    IsEquivalenceEdge X f.edge ↔ Nonempty (Edge.InvStruct f) := by
  constructor
  · rintro ⟨g, a, b, a2, a0, a1, b2, b0, b1⟩
    have gs : X.δ 1 g = y := by
      rw [← a0, ← f.tgt_eq, ← a2]
      exact (dd a (i := 0) (j := 1) (by decide) (by decide)).symm
    have gt : X.δ 0 g = x := by
      rw [← b2, ← f.src_eq, ← b0]
      exact dd b (i := 0) (j := 1) (by decide) (by decide)
    rw [f.src_eq] at a1
    rw [f.tgt_eq] at b1
    exact ⟨⟨Edge.mk g gs gt, .mk a a2 a0 a1, .mk b b2 b0 b1⟩⟩
  · rintro ⟨i⟩
    refine ⟨i.inv.edge, i.homInvId.simplex, i.invHomId.simplex,
      i.homInvId.d₂, i.homInvId.d₀, ?_, i.invHomId.d₂, i.invHomId.d₀, ?_⟩
    · rw [f.src_eq]
      exact i.homInvId.d₁
    · rw [f.tgt_eq]
      exact i.invHomId.d₁

private lemma compEdge [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    IsEquivalenceEdge X (X.δ 1 s) := by
  obtain ⟨x, y, z, f, g, k, t, rfl⟩ := Edge.CompStruct.exists_of_simplex s
  rw [t.d₂, invData] at h₂
  rw [t.d₀, invData] at h₀
  rw [t.d₁, invData]
  obtain ⟨a⟩ := h₂
  obtain ⟨b⟩ := h₀
  let c := b.inv.compStruct a.inv
  exact ⟨⟨_, Edge.assoc t (Edge.assoc' b.homInvId c (.idComp _)) a.homInvId,
    Edge.assoc c (Edge.assoc' a.invHomId t (.idComp _)) b.invHomId⟩⟩

private lemma coreEdge (f : (core X) _⦋1⦌) : IsEquivalenceEdge X f.val := by
  have eq : edgeInclusion (n := ⦋1⦌) 0 1 (by decide) = 𝟙 _ := by
    ext i
    fin_cases i <;> rfl
  have h := f.property 0 1 (by decide)
  rw [eq, op_id, X.map_id] at h
  exact h

private lemma memEdge (f : X _⦋1⦌) (hf : IsEquivalenceEdge X f) :
    f ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 2, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋1⦌) i j h).op f)
  intro i j hij
  by_cases h : i = j
  · subst j
    let v := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
    have eq : edgeInclusion i i hij = SimplexCategory.σ 0 ≫ v := by
      ext k
      fin_cases k <;> rfl
    rw [eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
    exact (invData (Edge.id (X.map v.op f))).2 ⟨.invStructId _⟩
  · have eq : edgeInclusion i j hij = 𝟙 _ := by
      obtain rfl : i = 0 := by omega
      obtain rfl : j = 1 := by omega
      ext k
      fin_cases k <;> rfl
    rw [eq, op_id, X.map_id]
    exact hf

private lemma viaFace (s : X _⦋n + 1⦌) (i j : Fin (n + 2)) (h : i ≤ j)
    (k : Fin (n + 2)) (hi : i ≠ k) (hj : j ≠ k)
    (hs : X.δ k s ∈ (coreSubcomplex X).obj _) :
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋n + 1⦌) i j h).op s) := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hi
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj
  have hij : i ≤ j := (Fin.succAboveOrderEmb k).le_iff_le.mp h
  have eq := edgeInclusion_comp (SimplexCategory.δ k) i j hij
  change _ = edgeInclusion (n := ⦋n + 1⦌) _ _ h at eq
  rw [← eq, op_comp, X.map_comp, ConcreteCategory.comp_apply]
  exact hs i j hij

private lemma memTriangle [Quasicategory X] (s : X _⦋2⦌)
    (h₂ : IsEquivalenceEdge X (X.δ 2 s)) (h₀ : IsEquivalenceEdge X (X.δ 0 s)) :
    s ∈ (coreSubcomplex X).obj _ := by
  change ∀ i j : Fin 3, ∀ h : i ≤ j,
    IsEquivalenceEdge X (X.map (edgeInclusion (n := ⦋2⦌) i j h).op s)
  intro i j hij
  by_cases h : i ≠ 0 ∧ j ≠ 0
  · exact viaFace s i j hij 0 h.1 h.2 (memEdge _ h₀)
  by_cases h' : i ≠ 2 ∧ j ≠ 2
  · exact viaFace s i j hij 2 h'.1 h'.2 (memEdge _ h₂)
  have h1 : i ≠ 1 ∧ j ≠ 1 := by
    revert h h' hij
    revert i j
    decide
  exact viaFace s i j hij 1 h1.1 h1.2 (memEdge _ (compEdge s h₂ h₀))

private lemma coreInv [Quasicategory X] (f : (core X) _⦋1⦌) :
    IsEquivalenceEdge (core X) f := by
  let e := Edge.mk f.val rfl rfl
  obtain ⟨i⟩ := (invData e).mp (coreEdge f)
  have hg := (invData i.inv).mpr ⟨i.invStructInv⟩
  have ha := memTriangle i.homInvId.simplex
    (i.homInvId.d₂.symm ▸ coreEdge f) (i.homInvId.d₀.symm ▸ hg)
  have hb := memTriangle i.invHomId.simplex
    (i.invHomId.d₂.symm ▸ hg) (i.invHomId.d₀.symm ▸ coreEdge f)
  exact ⟨⟨_, memEdge _ hg⟩, ⟨_, ha⟩, ⟨_, hb⟩, Subtype.ext i.homInvId.d₂,
    Subtype.ext i.homInvId.d₀, Subtype.ext i.homInvId.d₁, Subtype.ext i.invHomId.d₂,
    Subtype.ext i.invHomId.d₀, Subtype.ext i.invHomId.d₁⟩

private lemma coreInner [Quasicategory X] : Inner (core X) := by
  intro n k hk hkn f hf
  obtain ⟨s, hs⟩ := inner (X := X) n k hk hkn (fun i => (f i).val) (by
    intro i j hij hj hi hjk
    exact congrArg Subtype.val (hf i j hij hj hi hjk))
  have mem : s ∈ (coreSubcomplex X).obj _ := by
    cases n with
    | zero =>
      apply memTriangle
      · change IsEquivalenceEdge X (d X 2 s)
        exact (hs 2 (by omega) (by omega)).symm ▸ coreEdge (f 2)
      · change IsEquivalenceEdge X (d X 0 s)
        exact (hs 0 (by omega) (by omega)).symm ▸ coreEdge (f 0)
    | succ n =>
      intro i j hij
      change Fin (n + 4) at i j
      obtain ⟨l, hl, li, lj, lk⟩ :
          ∃ l : ℕ, l < n + 4 ∧ i.val ≠ l ∧ j.val ≠ l ∧ l ≠ k := by
        by_cases h : i.val ≠ 0 ∧ j.val ≠ 0
        · exact ⟨0, by omega⟩
        by_cases h' : i.val ≠ n + 3 ∧ j.val ≠ n + 3
        · exact ⟨n + 3, by omega⟩
        by_cases h'' : k = 1
        · exact ⟨2, by omega⟩
        exact ⟨1, by omega⟩
      let m : Fin (n + 4) := ⟨l, hl⟩
      refine viaFace s i j hij m (fun eq => li (congrArg Fin.val eq))
        (fun eq => lj (congrArg Fin.val eq)) ?_
      rw [← df m, hs _ (by omega) lk]
      exact (f l).property
  exact ⟨⟨s, mem⟩, fun i hi hik => Subtype.ext (hs i hi hik)⟩

end Helpers

/-- The actual equivalence-edge core of a quasicategory is a Kan complex. -/
public theorem quasicategory_core_kan (X : SSet) [SSet.Quasicategory X] :
  SSet.KanComplex (core X) := by
  exact kan coreInner coreInv

end WantedExt.AlgebraicGeometry.QuasicategoricalModelsWanted
