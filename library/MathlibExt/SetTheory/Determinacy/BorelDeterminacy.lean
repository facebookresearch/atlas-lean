/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Determinacy.GaleStewart
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Data.Stream.Defs
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Borel determinacy

For a nonempty discrete move space `A`, every payoff in the Borel σ-algebra of the product space
`ℕ → A` is determined.

## References

* [D. A. Martin, *Borel determinacy* (pp. 363–371)][martin1975borel] (not read; unverified).
* [D. A. Martin, *A purely inductive proof of Borel determinacy*
  (pp. 303–308)][martin1985inductive] (not read; unverified).
* [Y. N. Moschovakis, *Descriptive Set Theory* (§6A and Theorem 6F.1)][moschovakis2009descriptive].
* [S. Manthe, *A formalization of Borel determinacy in Lean* (§§2.2–2.3)][manthe2026borel].
-/

noncomputable section

open Set MeasureTheory MathlibExt.SetTheory.Determinacy

namespace MathlibExt.SetTheory.DeterminacyWanted

universe u v

private theorem exists_alphabet (A : Type u) : ∃ M : ZFSet.{u}, Nonempty (A ≃ M) := by
  refine ⟨(Cardinal.mk A).ord.toZFSet, Cardinal.lift_mk_eq'.mp ?_⟩
  simp [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet]

/-! ### Pruned arenas and Gale–Stewart determinacy -/

/-- The allowed next moves after each finite history. Nonemptiness rules out terminal positions. -/
private structure Arena (E : Type u) where
  moves : List E → Set E
  pruned : ∀ h, (moves h).Nonempty

private def Arena.body {E : Type u} (T : Arena E) : Set (ℕ → E) :=
  {x | ∀ n, x n ∈ T.moves (history x n)}

private def Arena.legal {E : Type u} (T : Arena E) (s : List E → E) : Prop :=
  ∀ h, s h ∈ T.moves h

private def Arena.repair {E : Type u} (T : Arena E) (h : List E) (a : E) : E := by
  classical
  exact if a ∈ T.moves h then a else (T.pruned h).choose

private theorem Arena.repair_mem {E : Type u} (T : Arena E) (h : List E) (a : E) :
    T.repair h a ∈ T.moves h := by
  classical
  simp only [repair]; split <;> first | assumption | exact (T.pruned h).choose_spec

private theorem Arena.repair_eq {E : Type u} (T : Arena E) {h : List E} {a : E}
    (ha : a ∈ T.moves h) : T.repair h a = a := by
  classical
  simp [repair, ha]

variable {E : Type u}

private def act (f : List E → E → E) (x : ℕ → E) (n : ℕ) : E :=
  f (List.ofFn fun i : Fin n => act f x i) (x n)
termination_by n
decreasing_by exact i.isLt

private theorem act_eq (f : List E → E → E) (x : ℕ → E) (n : ℕ) :
    act f x n = f (history (act f x) n) (x n) := by rw [act]; rfl

private theorem act_causal (f : List E → E → E) {x y : ℕ → E} {n : ℕ}
    (h : history x n = history y n) : history (act f x) n = history (act f y) n := by
  rw [history_eq_history_iff] at h ⊢
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [act_eq, act_eq, h i hi]
    congr 1
    exact history_eq_history_iff.mpr fun j hj => ih j hj (hj.trans hi)

private abbrev Agree {I : Type*} {V : Type*} (w : I → ℕ) (n : ℕ) (x y : I → V) :=
  ∀ i, w i < n → x i = y i

private abbrev Causal {I V : Type*} (w : I → ℕ) (f : (I → V) → I → V) :=
  ∀ n x y, Agree w n x y → Agree w n (f x) (f y)

private theorem causal_continuous [TopologicalSpace E] [DiscreteTopology E]
    {f : (ℕ → E) → ℕ → E} (h : Causal id f) : Continuous f := by
  apply continuous_def.mpr
  intro U hU
  have B := PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ => E)
  refine B.isOpen_iff.mpr fun x hx => ?_
  change f x ∈ U at hx
  obtain ⟨_, ⟨z, n, rfl⟩, hz, hs⟩ := B.exists_subset_of_mem_open hx hU
  refine ⟨_, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder _ _, fun y hy => hs ?_⟩
  exact PiNat.mem_cylinder_iff.mpr fun i hi =>
    (h n y x (PiNat.mem_cylinder_iff.mp hy) i hi).trans (PiNat.mem_cylinder_iff.mp hz i hi)

private theorem act_continuous [TopologicalSpace E] [DiscreteTopology E] (f : List E → E → E) :
    Continuous (act f) :=
  causal_continuous fun _ _ _ h =>
    history_eq_history_iff.mp (act_causal f (history_eq_history_iff.mpr h))

private def simulate (p : ℕ) (s : List E → E) (h : List E) (a : E) :=
  if h.length % 2 = p then s h else a

private theorem simulated_follows (p : ℕ) (s : List E → E) (x : ℕ → E) :
    Follows p s (act (simulate p s) x) := by
  intro n hn
  rw [act_eq]
  simp [simulate, length_history, hn]

private def onHist [Nonempty E] (f : List E → E → E) (h : List E) : List E :=
  history (act f (fun i => h.getD i (Classical.arbitrary E))) h.length

private theorem onHist_history [Nonempty E] (f : List E → E → E) (x : ℕ → E) (n : ℕ) :
    onHist f (history x n) = history (act f x) n := by
  simp only [onHist, length_history]
  apply act_causal
  apply history_eq_history_iff.mpr
  intro i hi
  rw [List.getD_eq_getElem?_getD, getElem?_history hi]
  rfl

/-- Read arbitrary moves as legal moves, repairing each at the already corrected history. -/
private def Arena.decode (T : Arena E) (x : ℕ → E) : T.body :=
  ⟨act T.repair x, fun i => by rw [act_eq]; exact T.repair_mem _ _⟩

/-- Use the simulated raw history so a repaired move does not change the strategy being followed. -/
private def Arena.push [Nonempty E] (T : Arena E) (p : ℕ) (s : List E → E) (h : List E) :=
  T.repair h (s (onHist (simulate p s) h))

private theorem Arena.decode_simulate [Nonempty E] (T : Arena E) (p : ℕ) (s : List E → E)
    (x : T.body) (hx : Follows p (T.push p s) x) :
    T.decode (act (simulate p s) x) = x := by
  apply Subtype.ext
  funext n
  change act T.repair (act (simulate p s) x) n = x.val n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [act_eq, history_eq_history_iff.mpr ih, act_eq]
    by_cases hp : n % 2 = p
    · simpa [simulate, length_history, hp, push, onHist_history] using (hx n hp).symm
    · simpa [simulate, length_history, hp] using T.repair_eq (x.prop n)

private def Arena.wins (T : Arena E) (p : ℕ) (U : Set T.body) :=
  ∃ s : List E → E, T.legal s ∧ ∀ x : T.body, Follows p s x → x ∈ U

private theorem Arena.wins_decode [Nonempty E] (T : Arena E) (p : ℕ) {U : Set T.body}
    (h : ∃ s : List E → E, ∀ y, Follows p s y → T.decode y ∈ U) : T.wins p U := by
  obtain ⟨s, hs⟩ := h
  refine ⟨T.push p s, fun h => T.repair_mem h _, fun x hx => ?_⟩
  rw [← T.decode_simulate p s x hx]
  exact hs _ (simulated_follows p s x)

private theorem Arena.open_determined [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) {U : Set T.body} (hU : IsOpen U) : T.wins 0 U ∨ T.wins 1 Uᶜ := by
  have hc : Continuous T.decode := (act_continuous T.repair).subtype_mk _
  rcases determined_of_isOpen (hU.preimage hc) with h | h
  · exact Or.inl (T.wins_decode 0 h)
  · exact Or.inr (T.wins_decode 1 h)

/-! ### Diagonals of sequences of causal maps -/

private abbrev Fixes {I V : Type*} (w : I → ℕ) (n : ℕ) (f : (I → V) → I → V) :=
  ∀ x, Agree w n (f x) x

private def down {X : Type*} (f : ℕ → X → X) (j : ℕ) : ℕ → X → X
  | 0 => id
  | d + 1 => f j ∘ down f (j + 1) d

private theorem down_add {X : Type*} (f : ℕ → X → X) (j d t : ℕ) (x : X) :
    down f j (d + t) x = down f j d (down f (j + d) t x) := by
  induction d generalizing j with
  | zero => simp [down]
  | succ d ih => simp [Nat.succ_add, down, ih, Nat.add_assoc]

private theorem down_causal {I V : Type*} {w : I → ℕ} {f : ℕ → (I → V) → I → V}
    (hc : ∀ j, Causal w (f j)) (j d : ℕ) : Causal w (down f j d) := by
  induction d generalizing j with
  | zero => exact fun _ _ _ h => h
  | succ d ih => exact fun n x y h => hc j n _ _ (ih (j + 1) n x y h)

private theorem down_fixed {I V : Type*} {w : I → ℕ} {f : ℕ → (I → V) → I → V} {k : ℕ}
    (hf : ∀ j, Fixes w (k + j) (f j)) (j d : ℕ) : Fixes w (k + j) (down f j d) := by
  induction d generalizing j with
  | zero => exact fun _ _ _ => rfl
  | succ d ih => exact fun x i hi => (hf j _ i hi).trans (ih (j + 1) x i (by omega))

section Diagonal

variable {I V : Type*} {w : I → ℕ} {f : ℕ → (I → V) → I → V} {k : ℕ}

private theorem down_stable (hc : ∀ j, Causal w (f j)) (hf : ∀ j, Fixes w (k + j) (f j))
    {j d e n : ℕ} (hd : n ≤ k + j + d) (he : n ≤ k + j + e) (x : I → V) :
    Agree w n (down f j d x) (down f j e x) := by
  have inc (a b : ℕ) (ha : n ≤ k + j + a) (hab : a ≤ b) :
      Agree w n (down f j b x) (down f j a x) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [down_add]
    exact down_causal hc j a n _ _ fun i hi => down_fixed hf (j + a) t x i (by omega)
  rcases le_total d e with h | h
  · exact fun i hi => (inc d e hd h i hi).symm
  · exact inc e d he h

private def diag (w : I → ℕ) (f : ℕ → (I → V) → I → V) (j : ℕ) (x : I → V) (i : I) :=
  down f j (w i + 1) x i

private theorem diag_agree (hc : ∀ j, Causal w (f j)) (hf : ∀ j, Fixes w (k + j) (f j))
    {j d n : ℕ} (hd : n ≤ k + j + d) (x : I → V) : Agree w n (diag w f j x) (down f j d x) :=
  fun i hi => down_stable hc hf (n := w i + 1) (by omega) (by omega) x i (by omega)

private theorem diag_causal (hc : ∀ j, Causal w (f j)) (j : ℕ) : Causal w (diag w f j) :=
  fun n x y h i hi => down_causal hc j (w i + 1) n x y h i hi

private theorem diag_fixed (hc : ∀ j, Causal w (f j)) (hf : ∀ j, Fixes w (k + j) (f j))
    (j : ℕ) : Fixes w (k + j) (diag w f j) :=
  fun x => diag_agree hc hf (d := 0) (by omega) x

private theorem diag_comm (hc : ∀ j, Causal w (f j)) (hf : ∀ j, Fixes w (k + j) (f j))
    (j : ℕ) (x : I → V) : f j (diag w f (j + 1) x) = diag w f j x := by
  funext i
  let n := w i + 1
  calc
    _ = f j (down f (j + 1) n x) i := hc j n _ _ (diag_agree hc hf (by omega) x) i (by omega)
    _ = down f j (n + 1) x i := rfl
    _ = _ := (diag_agree hc hf (d := n + 1) (n := n) (by omega) x i (by omega)).symm

private theorem down_compatible (y : ℕ → I → V) (j : ℕ)
    (h : ∀ t, f (j + t) (y (t + 1)) = y t) (a d : ℕ) :
    down f (j + a) d (y (a + d)) = y a := by
  induction d generalizing a with
  | zero => rfl
  | succ d ih =>
    rw [show a + (d + 1) = (a + 1) + d by omega]
    change f (j + a) (down f ((j + a) + 1) d (y ((a + 1) + d))) = y a
    rw [Nat.add_assoc, ih, h]

private theorem chain_agree (hf : ∀ j, Fixes w (k + j) (f j)) {j : ℕ} (y : ℕ → I → V)
    (h : ∀ t, f (j + t) (y (t + 1)) = y t) {a b n : ℕ} (ha : n ≤ k + j + a) (hb : n ≤ k + j + b) :
    Agree w n (y a) (y b) := by
  have inc (a b : ℕ) (ha : n ≤ k + j + a) (hab : a ≤ b) : Agree w n (y a) (y b) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    intro i hi
    calc
      _ = down f (j + a) d (y (a + d)) i := congrFun (down_compatible y j h a d).symm i
      _ = _ := down_fixed hf (j + a) d _ i (by omega)
  rcases le_total a b with hab | hab
  · exact inc a b ha hab
  · exact fun i hi => (inc b a hb hab i hi).symm

private theorem chain_limit (hc : ∀ j, Causal w (f j)) (hf : ∀ j, Fixes w (k + j) (f j))
    {j : ℕ} (y : ℕ → I → V) (h : ∀ t, f (j + t) (y (t + 1)) = y t) :
    ∃ z, diag w f j z = y 0 ∧ ∀ t n, n ≤ k + j + t → Agree w n z (y t) := by
  let z (i : I) := y (w i + 1) i
  have stable (t n : ℕ) (hn : n ≤ k + j + t) : Agree w n z (y t) :=
    fun i hi => chain_agree hf y h (n := w i + 1) (by omega) (by omega) i (by omega)
  refine ⟨z, ?_, stable⟩
  funext i
  let d := w i + 1
  calc
    _ = down f j d (y d) i := down_causal hc j d d _ _ (stable d d (by omega)) i (by omega)
    _ = _ := by simpa using congrFun (down_compatible y j h 0 d) i

end Diagonal

/-! ### Coverings and their inverse limits -/

/-- A projection of games together with causal strategy transfer, fixing the first `k` levels. -/
private structure Cover (k : ℕ) (U T : Arena E) where
  proj : (ℕ → E) → ℕ → E
  strat : ℕ → (List E → E) → List E → E
  pc : Causal id proj
  sc : ∀ p, Causal List.length (strat p)
  pf : Fixes id k proj
  sf : ∀ p, Fixes List.length k (strat p)
  fixed : ∀ h : List E, h.length < k → U.moves h = T.moves h
  pm : ∀ x ∈ U.body, proj x ∈ T.body
  sm : ∀ p s, U.legal s → T.legal (strat p s)
  liftRun : ∀ p s, U.legal s → ∀ x ∈ T.body, Follows p (strat p s) x →
    ∃ y ∈ U.body, Follows p s y ∧ proj y = x

private def Cover.base {T U : Arena E} {k : ℕ} (c : Cover k U T) (x : U.body) : T.body :=
  ⟨c.proj x.val, c.pm x.val x.prop⟩

private theorem Cover.cont [TopologicalSpace E] [DiscreteTopology E] {T U : Arena E} {k : ℕ}
    (c : Cover k U T) : Continuous c.base :=
  ((causal_continuous c.pc).comp continuous_subtype_val).subtype_mk _

private def Cover.refl (k : ℕ) (T : Arena E) : Cover k T T where
  proj := id
  strat _ := id
  pc _ _ _ h := h
  sc _ _ _ _ h := h
  pf _ _ _ := rfl
  sf _ _ _ _ := rfl
  fixed _ _ := rfl
  pm _ h := h
  sm _ _ h := h
  liftRun _ _ _ x hx h := ⟨x, hx, h, rfl⟩

private def Cover.comp {T U V : Arena E} {k a b : ℕ} (ha : k ≤ a) (hb : k ≤ b)
    (f : Cover a U T) (g : Cover b V U) : Cover k V T where
  proj := f.proj ∘ g.proj
  strat p := f.strat p ∘ g.strat p
  pc n x y h := f.pc n _ _ (g.pc n x y h)
  sc p n x y h := f.sc p n _ _ (g.sc p n x y h)
  pf x i h := (f.pf _ i (h.trans_le ha)).trans (g.pf x i (h.trans_le hb))
  sf p s i h := (f.sf p _ i (h.trans_le ha)).trans (g.sf p s i (h.trans_le hb))
  fixed h hh := (g.fixed h (hh.trans_le hb)).trans (f.fixed h (hh.trans_le ha))
  pm x hx := f.pm _ (g.pm x hx)
  sm p s hs := f.sm _ _ (g.sm p s hs)
  liftRun p s hs x hx h := by
    obtain ⟨y, hy, hfy, rfl⟩ := f.liftRun p _ (g.sm p s hs) x hx h
    obtain ⟨z, hz, hfz, rfl⟩ := g.liftRun p s hs y hy hfy
    exact ⟨z, hz, hfz, rfl⟩

private theorem down_mem {X : Type*} (P : ℕ → X → Prop) (f : ℕ → X → X)
    (hf : ∀ j x, P (j + 1) x → P j (f j x)) (j d : ℕ) (x : X) (hx : P (j + d) x) :
    P j (down f j d x) := by
  induction d generalizing j with
  | zero => exact hx
  | succ d ih => exact hf j _ (ih (j + 1) (by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hx))

private def fusionArena (T : ℕ → Arena E) : Arena E where
  moves h := (T (h.length + 1)).moves h
  pruned h := (T (h.length + 1)).pruned h

section Fusion

variable {k : ℕ} {T : ℕ → Arena E} (c : ∀ j, Cover (k + j) (T (j + 1)) (T j))

include c

private theorem moves_stable (h : List E) {j : ℕ} (hj : h.length < k + j) :
    (fusionArena T).moves h = (T j).moves h := by
  have inc (a b : ℕ) (ha : h.length < k + a) (hab : a ≤ b) : (T b).moves h = (T a).moves h := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction d with
    | zero => rfl
    | succ d ih => exact ((c (a + d)).fixed h (by omega)).trans ih
  change (T (h.length + 1)).moves h = _
  rcases le_total j (h.length + 1) with a | a
  · exact inc j _ hj a
  · exact (inc _ j (by omega) a).symm

private theorem lift_body_prefix (x : (fusionArena T).body) {n m : ℕ} (hn : n ≤ k + m) :
    ∃ y ∈ (T m).body, Agree id n y x.val := by
  refine ⟨_, ((T m).decode x).prop, ?_⟩
  change Agree id n (act (T m).repair x) x.val
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [act_eq, history_eq_history_iff.mpr (fun j hj => ih j hj (hj.trans hi))]
    apply Arena.repair_eq
    rw [← moves_stable c _ (by simpa [length_history] using lt_of_lt_of_le hi hn)]
    exact x.prop i

private theorem diag_pm (j : ℕ) (x : ℕ → E) (hx : x ∈ (fusionArena T).body) :
    diag id (fun i => (c i).proj) j x ∈ (T j).body := by
  intro i
  let n := i + 1
  obtain ⟨y, hy, hxy⟩ := lift_body_prefix c ⟨x, hx⟩ (n := n) (m := j + n) (by omega)
  let f t := (c t).proj
  have hc t : Causal id (f t) := (c t).pc
  have hf t : Fixes id (k + t) (f t) := (c t).pf
  have he : Agree id n (diag id f j x) (down f j n y) := fun t ht =>
    (diag_agree hc hf (by omega) x t ht).trans
      (down_causal hc j n n y x hxy t ht).symm
  have hm := down_mem (fun t z => z ∈ (T t).body) f (fun t => (c t).pm) j n y hy i
  change diag id f j x i ∈ (T j).moves (history (diag id f j x) i)
  rwa [he i (by exact Nat.lt_succ_self _), history_eq_history_iff.mpr
    (fun t ht => he t (Nat.lt_succ_of_lt ht))]

private theorem diag_sm (p j : ℕ) (s : List E → E) (hs : (fusionArena T).legal s) :
    (T j).legal (diag List.length (fun i => (c i).strat p) j s) := by
  intro h
  let n := h.length + 1
  let f t := (c t).strat p
  let a g := (T (j + n)).repair g (s g)
  have hsa : Agree List.length n s a := by
    intro g hg
    apply (Arena.repair_eq _ ?_).symm
    rw [← moves_stable c _ (by omega)]
    exact hs g
  have he := down_causal (fun t => (c t).sc p) j n n s a hsa h (by omega)
  change down f j n s h ∈ (T j).moves h
  rw [he]
  exact down_mem (fun i => (T i).legal) f (fun t => (c t).sm p) j n a
    (fun g => (T (j + n)).repair_mem g _) h

private theorem diag_lift (p j : ℕ) (s : List E → E) (hs : (fusionArena T).legal s)
    (x : (T j).body) (hx : Follows p (diag List.length (fun i => (c i).strat p) j s) x) :
    ∃ z ∈ (fusionArena T).body, Follows p s z ∧ diag id (fun i => (c i).proj) j z = x.val := by
  let ss i := diag List.length (fun i => (c i).strat p) i s
  let Y t := {y : ℕ → E // y ∈ (T (j + t)).body ∧ Follows p (ss (j + t)) y}
  have next (t : ℕ) (y : Y t) : ∃ z : Y (t + 1), (c (j + t)).proj z.val = y.val := by
    have hh := y.prop.2
    change Follows p (diag List.length _ (j + t) s) y.val at hh
    rw [← diag_comm (fun a => (c a).sc p) (fun a => (c a).sf p)] at hh
    obtain ⟨z, hz, hsf, hpr⟩ := (c (j + t)).liftRun p _ (diag_sm c p _ s hs) y.val y.prop.1 hh
    exact ⟨⟨z, hz, hsf⟩, hpr⟩
  let y : (t : ℕ) → Y t := Nat.rec ⟨x.val, x.prop, hx⟩ fun t a => (next t a).choose
  have hy t : (c (j + t)).proj (y (t + 1)).val = (y t).val := (next t (y t)).choose_spec
  obtain ⟨z, hz, agree⟩ := chain_limit (fun a => (c a).pc) (fun a => (c a).pf)
    (fun t => (y t).val) hy
  have atDepth (i : ℕ) : Agree id (i + 1) z (y (i + 1)).val := agree (i + 1) (i + 1) (by omega)
  have hist (i : ℕ) : history z i = history (y (i + 1)).val i :=
    history_eq_history_iff.mpr fun a ha => atDepth i a (Nat.lt_succ_of_lt ha)
  refine ⟨z, fun i => ?_, fun i hi => ?_, hz⟩
  · rw [atDepth i i (Nat.lt_succ_self i), hist, moves_stable c _
      (j := j + (i + 1)) (by rw [length_history]; omega)]
    exact (y (i + 1)).prop.1 i
  · rw [atDepth i i (Nat.lt_succ_self i), hist, (y (i + 1)).prop.2 i hi]
    exact diag_fixed (fun a => (c a).sc p) (fun a => (c a).sf p) _ _ _
      (by rw [length_history]; omega)

/-- Project the levelwise limit onto stage `j`; moves and strategies
both stabilize at finite depth. -/
private def fusionCover (j : ℕ) : Cover (k + j) (fusionArena T) (T j) where
  proj := diag id (fun i => (c i).proj) j
  strat p := diag List.length (fun i => (c i).strat p) j
  pc := diag_causal (fun i => (c i).pc) _
  sc p := diag_causal (fun i => (c i).sc p) _
  pf := diag_fixed (fun i => (c i).pc) (fun i => (c i).pf) _
  sf p := diag_fixed (fun i => (c i).sc p) (fun i => (c i).sf p) _
  fixed _ := moves_stable c _
  pm := diag_pm c j
  sm p := diag_sm c p j
  liftRun p s hs x hx := diag_lift c p j s hs ⟨x, hx⟩

private theorem fusion_comm (j : ℕ) (x : (fusionArena T).body) :
    (c j).base ((fusionCover c (j + 1)).base x) = (fusionCover c j).base x :=
  Subtype.ext (diag_comm (fun i => (c i).pc) (fun i => (c i).pf) j x.val)

end Fusion

/-! ### Continuous pullbacks and the Borel induction -/

/-- All legal moves belong to one ZFC set, uniformly in the history. -/
private def Bounded (T : Arena ZFSet.{u}) : Prop :=
  ∃ M : ZFSet.{u}, ∀ h a, a ∈ T.moves h → a ∈ M

private theorem fusion_bounded {T : ℕ → Arena ZFSet.{u}} (hb : ∀ i, Bounded (T i)) :
    Bounded (fusionArena T) := by
  choose M hM using hb
  exact ⟨ZFSet.iUnion M, fun h a ha => ZFSet.mem_iUnion.mpr ⟨_, hM (h.length + 1) h a ha⟩⟩

private local instance zfTopo : TopologicalSpace ZFSet.{u} := ⊥
private local instance zfDiscrete : DiscreteTopology ZFSet.{u} := ⟨rfl⟩

private structure Refinement (T : Arena ZFSet.{u}) (U : Set T.body) (k : ℕ) where
  arena : Arena ZFSet.{u}
  bounded : Bounded arena
  cover : Cover k arena T
  clopen : IsClopen (cover.base ⁻¹' U)

private abbrev OpenRefinement.{w} := ∀ (T : Arena ZFSet.{w}), Bounded T → ∀ (U : Set T.body),
  IsOpen U → ∀ k, Nonempty (Refinement T U k)

private structure Stage (X : Type v) [TopologicalSpace X] where
  arena : Arena ZFSet.{u}
  bounded : Bounded arena
  eval : arena.body → X
  cont : Continuous eval

private def Stage.step {X : Type v} [TopologicalSpace X] (s : Stage.{u, v} X) {U : Set X} {k : ℕ}
    (r : Refinement s.arena (s.eval ⁻¹' U) k) : Stage X :=
  ⟨r.arena, r.bounded, s.eval ∘ r.cover.base, s.cont.comp r.cover.cont⟩

/-- Pullbacks along every continuous evaluation have clopen refinements at every depth. -/
private def Unravels {X : Type v} [TopologicalSpace X] (U : Set X) : Prop :=
  ∀ (s : Stage.{u, v} X) (k : ℕ), Nonempty (Refinement s.arena (s.eval ⁻¹' U) k)

/-- Refine each summand on the preceding arena, then refine the resulting
open union on the limit. -/
private theorem union_unravels {X : Type v} [TopologicalSpace X] (ho : OpenRefinement.{u})
    (U : ℕ → Set X) (hU : ∀ n, Unravels.{u, v} (U n)) : Unravels.{u, v} (⋃ n, U n) := by
  intro s k
  let r (n : ℕ) (a : Stage.{u, v} X) := (hU n a (k + n)).some
  let a : ℕ → Stage.{u, v} X := Nat.rec s (fun n a => a.step (r n a))
  let T n := (a n).arena
  let c (n : ℕ) : Cover (k + n) (T (n + 1)) (T n) := (r n (a n)).cover
  let L := fusionCover c
  have he (n : ℕ) (z : (fusionArena T).body) : (a n).eval ((L n).base z) =
      s.eval ((L 0).base z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (a n).eval ((c n).base ((L (n + 1)).base z)) = _
      rwa [fusion_comm c n z]
  have oh (n : ℕ) : IsOpen ((s.eval ∘ (L 0).base) ⁻¹' U n) := by
    have op := ((r n (a n)).clopen.isOpen).preimage (L (n + 1)).cont
    convert op using 1
    ext z
    exact Iff.of_eq (congrArg (· ∈ U n) (he (n + 1) z).symm)
  have op := isOpen_iUnion oh
  rw [← Set.preimage_iUnion] at op
  let b := (ho (fusionArena T) (fusion_bounded fun i => (a i).bounded) _ op k).some
  exact ⟨⟨b.arena, b.bounded, (L 0).comp (by omega) le_rfl b.cover, b.clopen⟩⟩

private theorem borel_unravels {X : Type v} [TopologicalSpace X] (ho : OpenRefinement.{u})
    {U : Set X} (hU : MeasurableSet[borel X] U) : Unravels.{u, v} U := by
  change MeasurableSpace.GenerateMeasurable {V : Set X | IsOpen V} U at hU
  induction hU with
  | basic V h => exact fun s k => ho s.arena s.bounded _ ((show IsOpen V from h).preimage s.cont) k
  | empty => exact fun s k => ho s.arena s.bounded _ (isOpen_empty.preimage s.cont) k
  | compl V _ ih =>
    intro s k
    obtain ⟨a⟩ := ih s k
    exact ⟨⟨a.arena, a.bounded, a.cover, a.clopen.compl⟩⟩
  | iUnion V _ ih => exact union_unravels ho V ih

private theorem Cover.push_wins {T U : Arena E} {k p : ℕ} (c : Cover k U T) {S : Set T.body}
    (h : U.wins p (c.base ⁻¹' S)) : T.wins p S := by
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨_, c.sm p s hs, fun x hx => ?_⟩
  obtain ⟨y, hy, hfy, hp⟩ := c.liftRun p s hs x x.prop hx
  have he : c.base ⟨y, hy⟩ = x := Subtype.ext hp
  rw [← he]
  exact hw ⟨y, hy⟩ hfy

private def constArena (M : ZFSet.{u}) (hm : Nonempty M) : Arena ZFSet.{u} where
  moves _ := M
  pruned _ := ⟨hm.some.val, hm.some.prop⟩

private theorem of_const_wins {A : Type u} {M : ZFSet.{u}} (hm : Nonempty M) (e : A ≃ M)
    {p : ℕ} {W : Set (ℕ → A)}
    (hw : (constArena M hm).wins p ((fun x n => e.symm ⟨x.val n, x.prop n⟩) ⁻¹' W)) :
    ∃ s : List A → A, ∀ x, Follows p s x → x ∈ W := by
  obtain ⟨s, hs, hw⟩ := hw
  let enc (a : A) := (e a).val
  refine ⟨fun h => e.symm ⟨s (h.map enc), hs _⟩, fun x hx => ?_⟩
  let y : (constArena M hm).body := ⟨enc ∘ x, fun n => (e (x n)).prop⟩
  have hy : Follows p s y := by
    intro n hn
    have he : history y n = (history x n).map enc := by simp [y, history, Function.comp_def]
    rw [he]
    exact congrArg Subtype.val (e.eq_symm_apply.mp (hx n hn))
  simpa [y, enc] using hw y hy

private theorem determined_of_openRefinement (ho : OpenRefinement.{u}) {A : Type u} [Nonempty A]
    {S : Set (ℕ → A)} (hS : let _aTopology : TopologicalSpace A := ⊥;
      MeasurableSet[borel (ℕ → A)] S) : Determined S := by
  let aTopology : TopologicalSpace A := ⊥
  obtain ⟨M, ⟨e⟩⟩ := exists_alphabet A
  let hm : Nonempty M := Nonempty.map e inferInstance
  let T := constArena M hm
  let f (x : T.body) (n : ℕ) := e.symm ⟨x.val n, x.prop n⟩
  have hc : Continuous f := by
    apply continuous_pi
    intro n
    have hd : Continuous (fun x : T.body => (⟨x.val n, x.prop n⟩ : M)) :=
      ((continuous_apply n).comp continuous_subtype_val).subtype_mk _
    exact continuous_of_discreteTopology.comp hd
  let st : Stage.{u, u} (ℕ → A) := ⟨T, ⟨M, fun _ _ h => h⟩, f, hc⟩
  obtain ⟨r⟩ := borel_unravels ho hS st 0
  rcases Arena.open_determined _ r.clopen.isOpen with h | h
  · exact Or.inl (of_const_wins hm e (r.cover.push_wins h))
  · exact Or.inr (of_const_wins (W := Sᶜ) hm e (r.cover.push_wins (S := (f ⁻¹' S)ᶜ) h))

/-! ### Fixing an additional level of play -/

private def Arena.tail (T : Arena E) (a : E) : Arena E where
  moves h := T.moves (a :: h)
  pruned _ := T.pruned _

private def Arena.join (T : Arena E) (F : E → Arena E) : Arena E where
  moves
    | [] => T.moves []
    | a :: h => (F a).moves h
  pruned h := by cases h with
    | nil => exact T.pruned []
    | cons a h => exact (F a).pruned h

private theorem history_tail (x : ℕ → E) (i : ℕ) :
    history x (i + 1) = x 0 :: history (fun j => x (j + 1)) i := by
  simp [history, List.ofFn_succ]

private theorem body_iff_tail (T : Arena E) (x : ℕ → E) :
    x ∈ T.body ↔ x 0 ∈ T.moves [] ∧ (fun n => x (n + 1)) ∈ (T.tail (x 0)).body := by
  constructor
  · intro h
    exact ⟨by simpa [history] using h 0,
      fun n => by simpa [Arena.tail, history_tail] using h (n + 1)⟩
  · rintro ⟨h, h'⟩ (_ | n)
    · simpa [history] using h
    · simpa only [Arena.tail, history_tail] using h' n

private theorem join_body (T : Arena E) (F : E → Arena E) (x : ℕ → E) :
    x ∈ (T.join F).body ↔ x 0 ∈ T.moves [] ∧ (fun n => x (n + 1)) ∈ (F (x 0)).body :=
  body_iff_tail _ _

private def flipTurn (p : ℕ) := if p = 0 then 1 else if p = 1 then 0 else p

private theorem flip_turn (n p : ℕ) : (n + 1) % 2 = p ↔ n % 2 = flipTurn p := by
  unfold flipTurn
  split <;> first | omega | (split <;> omega)

private theorem follows_tail (p : ℕ) (s : List E → E) (x : ℕ → E) :
    Follows p s x ↔ (p = 0 → x 0 = s []) ∧
      Follows (flipTurn p) (fun h => s (x 0 :: h)) (fun n => x (n + 1)) := by
  constructor
  · intro h
    refine ⟨fun hp => by simpa [history] using h 0 (by omega), fun n hn => ?_⟩
    simpa only [history_tail] using h (n + 1) ((flip_turn n p).mpr hn)
  · rintro ⟨h, h'⟩ (_ | n) hn
    · simpa [history] using h (by omega)
    · simpa only [history_tail] using h' n ((flip_turn n p).mp hn)

section Join

variable {T : Arena E} {F : E → Arena E} {k : ℕ} (c : ∀ a, Cover k (F a) (T.tail a))

private def branchProj (x : ℕ → E) := Stream'.cons (x 0) ((c (x 0)).proj fun n => x (n + 1))

private def branchStrat (p : ℕ) (s : List E → E) : List E → E
  | [] => s []
  | a :: h => (c a).strat (flipTurn p) (fun g => s (a :: g)) h

/-- Keep the first move and use its continuation cover; the roles swap in each continuation. -/
private def branchCover : Cover (k + 1) (T.join F) T where
  proj := branchProj c
  strat := branchStrat c
  pc n x y h i hi := by
    cases i with
    | zero => exact h 0 hi
    | succ i =>
      change id (i + 1) < n at hi
      have h0 : x 0 = y 0 := h 0 (by change 0 < n; omega)
      change (c (x 0)).proj (fun j => x (j + 1)) i = (c (y 0)).proj (fun j => y (j + 1)) i
      rw [h0]
      exact (c _).pc (n - 1) _ _ (fun j hj => h (j + 1) (by dsimp at *; omega))
        i (by dsimp at *; omega)
  sc p n s t h g hg := by
    cases g with
    | nil => exact h [] hg
    | cons a g =>
      exact (c a).sc (flipTurn p) (n - 1) (fun h => s (a :: h)) (fun h => t (a :: h))
        (fun z hz => h (a :: z) (by simp only [List.length_cons]; omega)) g
        (by simp only [List.length_cons] at hg; omega)
  pf x i hi := by
    cases i with
    | zero => rfl
    | succ i => exact (c (x 0)).pf (fun j => x (j + 1)) i (by dsimp at *; omega)
  sf p s h hh := by
    cases h with
    | nil => rfl
    | cons a h => exact (c a).sf _ (fun z => s (a :: z)) h (by simpa using hh)
  fixed h hh := by
    cases h with
    | nil => rfl
    | cons a h => exact (c a).fixed h (by simpa using hh)
  pm x hx := by
    obtain ⟨ha, ht⟩ := (join_body T F x).mp hx
    exact (body_iff_tail T _).mpr ⟨ha, (c _).pm _ ht⟩
  sm p s hs g := by
    cases g with
    | nil => exact hs []
    | cons a g => exact (c a).sm _ (fun h => s (a :: h)) (fun h => hs (a :: h)) g
  liftRun p s hs x hx hfx := by
    obtain ⟨ha, ht⟩ := (body_iff_tail T x).mp hx
    obtain ⟨hf₀, hft⟩ := (follows_tail _ _ _).mp hfx
    obtain ⟨z, hz, hst, hp⟩ := (c (x 0)).liftRun _ (fun h => s (x 0 :: h))
      (fun h => hs (x 0 :: h)) _ ht hft
    refine ⟨Stream'.cons (x 0) z, (join_body T F _).mpr ⟨ha, hz⟩,
      (follows_tail _ _ _).mpr ⟨hf₀, hst⟩, ?_⟩
    funext i
    cases i with
    | zero => rfl
    | succ i => exact congrFun hp i

end Join

private def Arena.prepend (T : Arena E) (a : T.moves []) (y : (T.tail a).body) : T.body :=
  ⟨Stream'.cons a y.val, (body_iff_tail _ _).mpr ⟨a.prop, y.prop⟩⟩

private theorem Arena.prepend_cont [TopologicalSpace E] (T : Arena E) (a : T.moves []) :
    Continuous (T.prepend a) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  rintro (_ | n)
  · exact continuous_const
  · exact (continuous_apply n).comp continuous_subtype_val

private theorem Arena.isOpen_of_fibres [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    {U : Set T.body} (hU : ∀ a : T.moves [], IsOpen (T.prepend a ⁻¹' U)) : IsOpen U := by
  choose V hV eqV using fun a => isOpen_induced_iff.mp (hU a)
  let head (x : T.body) : E := x.val 0
  let rest (x : T.body) (n : ℕ) : E := x.val (n + 1)
  have ch : Continuous head := (continuous_apply 0).comp continuous_subtype_val
  have cr : Continuous rest :=
    continuous_pi fun n => (continuous_apply (n + 1)).comp continuous_subtype_val
  have eq : U = ⋃ a : T.moves [], (head ⁻¹' {a.val}) ∩ (rest ⁻¹' V a) := by
    ext x
    let a : T.moves [] := ⟨x.val 0, ((body_iff_tail T _).mp x.prop).1⟩
    let y : (T.tail a).body := ⟨rest x, ((body_iff_tail T _).mp x.prop).2⟩
    have he : T.prepend a y = x := Subtype.ext (funext fun n => by cases n <;> rfl)
    have hh := Set.ext_iff.mp (eqV a) y
    change rest x ∈ V a ↔ T.prepend a y ∈ U at hh
    rw [he] at hh
    constructor
    · intro hx
      exact mem_iUnion.mpr ⟨a, rfl, hh.mpr hx⟩
    · intro hx
      obtain ⟨b, hab, hb⟩ := mem_iUnion.mp hx
      have eb : a = b := Subtype.ext hab
      exact hh.mp (eb ▸ hb)
  rw [eq]
  exact isOpen_iUnion fun a => ((isOpen_discrete _).preimage ch).inter ((hV a).preimage cr)

private abbrev RootRefinement.{w} := ∀ (T : Arena ZFSet.{w}), Bounded T → ∀ (U : Set T.body),
  IsOpen U → Nonempty (Refinement T U 0)

private theorem openRefinement_of_root (hroot : RootRefinement.{u}) : OpenRefinement.{u} := by
  classical
  intro T hT U hU k
  induction k generalizing T with
  | zero => exact hroot T hT U hU
  | succ k ih =>
    obtain ⟨M, hm⟩ := hT
    have bt (a : ZFSet) : Bounded (T.tail a) := ⟨M, fun h => hm (a :: h)⟩
    let V (a : ZFSet) : Set (T.tail a).body :=
      if ha : a ∈ T.moves [] then T.prepend ⟨a, ha⟩ ⁻¹' U else ∅
    have aux (a : ZFSet) : ∃ r : Refinement (T.tail a) (V a) k,
        a ∉ T.moves [] → r.arena = T.tail a := by
      by_cases ha : a ∈ T.moves []
      · have op : IsOpen (V a) := by
          simpa only [V, dite_eq_left ha] using hU.preimage (T.prepend_cont ⟨a, ha⟩)
        exact ⟨(ih _ (bt a) _ op).some, fun h => (h ha).elim⟩
      · have ec : IsClopen (∅ : Set (T.tail a).body) := isClopen_empty
        exact ⟨⟨T.tail a, bt a, Cover.refl k _, by simpa [V, ha] using ec⟩, fun _ => rfl⟩
    let r (a : ZFSet) := (aux a).choose
    let F (a : ZFSet) := (r a).arena
    let c (a : ZFSet) := (r a).cover
    let C := branchCover c
    have fiber (a : T.moves []) : IsClopen ((T.join F).prepend a ⁻¹' (C.base ⁻¹' U)) := by
      change IsClopen ((c a).base ⁻¹' (T.prepend a ⁻¹' U))
      simpa only [V, dite_eq_left a.prop] using (r a.val).clopen
    have cc : IsClopen (C.base ⁻¹' U) := ⟨isOpen_compl_iff.mp
      ((T.join F).isOpen_of_fibres (fun a => (fiber a).compl.isOpen)),
      (T.join F).isOpen_of_fibres (fun a => (fiber a).isOpen)⟩
    choose B hB using fun a : T.moves [] => (r a.val).bounded
    let incl : T.moves [] → M := fun a => ⟨a.val, hm [] a.val a.prop⟩
    have smallRoot : Small.{u} (T.moves []) := small_of_injective (f := incl)
      (fun _ _ h => Subtype.ext (congrArg (fun a : M => a.val) h))
    refine ⟨⟨T.join F, ⟨M ∪ ZFSet.iUnion B, ?_⟩, C, cc⟩⟩
    rintro (_ | ⟨a, h⟩) b hb
    · exact ZFSet.mem_union.mpr (Or.inl (hm [] b hb))
    · change b ∈ (F a).moves h at hb
      by_cases ha : a ∈ T.moves []
      · exact ZFSet.mem_union.mpr (Or.inr (ZFSet.mem_iUnion.mpr ⟨⟨a, ha⟩, hB _ h b hb⟩))
      · change b ∈ (r a).arena.moves h at hb
        rw [(aux a).choose_spec ha] at hb
        exact ZFSet.mem_union.mpr (Or.inl (hm (a :: h) b hb))

private theorem determined_of_rootRefinement (hroot : RootRefinement.{u}) {A : Type u}
    [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] {S : Set (ℕ → A)}
    (hS : MeasurableSet[borel (ℕ → A)] S) : Determined S := by
  obtain rfl : ‹TopologicalSpace A› = ⊥ := DiscreteTopology.eq_bot
  exact determined_of_openRefinement (openRefinement_of_root hroot) hS

/-! ### Reaching finite targets and avoiding them -/

private theorem Arena.closed_determined [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) {U : Set T.body} (hU : IsClosed U) : T.wins 0 U ∨ T.wins 1 Uᶜ := by
  have hc : Continuous T.decode := (act_continuous T.repair).subtype_mk _
  rcases determined_of_isClosed (hU.preimage hc) with h | h
  · exact Or.inl (T.wins_decode 0 h)
  · exact Or.inr (T.wins_decode 1 h)

private def Arena.sub (T : Arena E) (h : List E) : Arena E where
  moves g := T.moves (h ++ g)
  pruned _ := T.pruned _

private def reaches (D : Set (List E)) (h : List E) (x : ℕ → E) : Prop :=
  ∃ n, h ++ history x n ∈ D

private theorem reaches_open [TopologicalSpace E] [DiscreteTopology E] (D : Set (List E))
    (h : List E) :
    IsOpen {x : ℕ → E | reaches D h x} := by
  refine (PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ => E)).isOpen_iff.mpr ?_
  rintro x ⟨n, hn⟩
  refine ⟨PiNat.cylinder x n, ⟨x, n, rfl⟩, PiNat.self_mem_cylinder _ _, fun y hy => ⟨n, ?_⟩⟩
  rwa [history_eq_history_iff.mpr (PiNat.mem_cylinder_iff.mp hy)]

private def Arena.canAvoid (T : Arena E) (D : Set (List E)) (p : ℕ) (h : List E) :=
  (T.sub h).wins ((p + h.length) % 2) {x | reaches D h x}ᶜ

private theorem Arena.force_of_not_canAvoid [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) (D : Set (List E)) (p : ℕ) (h : List E) (hn : ¬ T.canAvoid D p h) :
    (T.sub h).wins ((p + h.length + 1) % 2) {x | reaches D h x} := by
  have op : IsOpen {x : (T.sub h).body | reaches D h x} :=
    (reaches_open D h).preimage continuous_subtype_val
  by_cases hp : (p + h.length) % 2 = 0
  · rcases (T.sub h).closed_determined op.isClosed_compl with w | w
    · exact (hn (by simpa only [canAvoid, hp] using w)).elim
    · rw [show (p + h.length + 1) % 2 = 1 by omega]
      simpa only [compl_compl] using w
  · rcases (T.sub h).open_determined op with w | w
    · rwa [show (p + h.length + 1) % 2 = 0 by omega]
    · exact (hn (by simpa only [canAvoid, show (p + h.length) % 2 = 1 by omega] using w)).elim

private theorem Arena.avoid_step (T : Arena E) (D : Set (List E)) (p : ℕ) {h : List E}
    (hw : T.canAvoid D p h) : ∃ b ∈ T.moves h, ∀ a ∈ T.moves h,
    ((p + h.length) % 2 = 0 → a = b) → T.canAvoid D p (h ++ [a]) := by
  obtain ⟨s, hs, hw⟩ := hw
  refine ⟨s [], by simpa [sub] using hs [], fun a ha hab => ?_⟩
  let q := (p + h.length) % 2
  have hf : flipTurn q = (p + (h++[a]).length) % 2 := by
    simp only [List.length_append, List.length_singleton, flipTurn, q]
    split <;> first | omega | (split <;> omega)
  refine ⟨fun g => s (a :: g), fun g => by simpa [sub, List.append_assoc] using hs (a :: g), ?_⟩
  intro y hy hit
  have hy' : y.val ∈ ((T.sub h).tail a).body := fun i => by
    simpa only [tail, sub, List.append_assoc, List.singleton_append] using y.prop i
  let x : (T.sub h).body := ⟨Stream'.cons a y.val, (body_iff_tail _ _).mpr
    ⟨by simpa only [Stream'.cons, sub, List.append_nil] using ha, hy'⟩⟩
  have hx : Follows q s x := (follows_tail q s _).mpr ⟨hab, hf ▸ hy⟩
  apply hw x hx
  obtain ⟨n, hn⟩ := hit
  refine ⟨n + 1, ?_⟩
  rw [history_tail x.val n]
  change h ++ a :: history y.val n ∈ D
  simpa only [List.append_assoc, List.singleton_append] using hn

private theorem Arena.not_hit_canAvoid (T : Arena E) (D : Set (List E)) (p : ℕ) {h : List E}
    (hw : T.canAvoid D p h) : h ∉ D := by
  obtain ⟨s, hs, hw⟩ := hw
  let x := play s s
  have eqn (n : ℕ) : x n = s (history x n) := by simp [x, play_eq s s n]
  have hx : x ∈ (T.sub h).body := fun i => eqn i ▸ hs _
  intro hh
  exact hw ⟨x, hx⟩ (fun i _ => eqn i) ⟨0, by simpa [history] using hh⟩

/-- Restrict the avoiding player to successors that preserve avoidance while this is possible. -/
private def Arena.safe (T : Arena E) (D : Set (List E)) (p : ℕ) : Arena E := by
  classical
  let N h := {a ∈ T.moves h | T.canAvoid D p (h ++ [a])}
  refine ⟨fun h => if T.canAvoid D p h then N h else T.moves h, fun h => ?_⟩
  split
  · next hw =>
      obtain ⟨b, hb, hw'⟩ := T.avoid_step D p hw
      exact ⟨b, hb, hw' b hb (fun _ => rfl)⟩
  · exact T.pruned h

private theorem Arena.safe_moves (T : Arena E) (D : Set (List E)) (p : ℕ) (h : List E) :
    (T.safe D p).moves h = {a ∈ T.moves h | T.canAvoid D p h → T.canAvoid D p (h ++ [a])} := by
  classical
  by_cases hw : T.canAvoid D p h <;> simp [Arena.safe, hw]

private theorem Arena.opponent_unrestricted (T : Arena E) (D : Set (List E)) (p : ℕ)
    {h : List E} (opp : (p + h.length) % 2 ≠ 0) : (T.safe D p).moves h = T.moves h := by
  ext a
  rw [T.safe_moves]
  refine ⟨And.left, fun ha => ⟨ha, fun hw => ?_⟩⟩
  obtain ⟨_, _, h'⟩ := T.avoid_step D p hw
  exact h' a ha (fun hp => (opp hp).elim)

private theorem Arena.avoids_on_safe (T : Arena E) (D : Set (List E)) (p : ℕ)
    (h₀ : T.canAvoid D p []) {x : ℕ → E} (hx : x ∈ (T.safe D p).body) (n : ℕ) :
    history x n ∉ D := by
  apply T.not_hit_canAvoid D p
  induction n with
  | zero => simpa [history] using h₀
  | succ n ih =>
    have hxn := hx n
    rw [T.safe_moves] at hxn
    rw [history_succ]
    exact hxn.2 ih

private def certifies (T : Arena E) (U : Set T.body) : Set (List E) :=
  {h | ∀ x : T.body, history x h.length = h → x ∈ U}

private theorem certified_iff [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    {U : Set T.body} (hU : IsOpen U) (x : T.body) : x ∈ U ↔ ∃ n, history x n ∈ certifies T U := by
  refine ⟨fun hx => ?_, fun ⟨n, hn⟩ => hn x (by rw [length_history])⟩
  obtain ⟨V, hV, he⟩ := isOpen_induced_iff.mp hU
  have hxV : x.val ∈ V := by rwa [← he] at hx
  obtain ⟨_, ⟨z, n, rfl⟩, hz, hs⟩ :=
    (PiNat.isTopologicalBasis_cylinders (E := fun _ : ℕ => E)).exists_subset_of_mem_open hxV hV
  refine ⟨n, fun y hy => ?_⟩
  rw [length_history] at hy
  rw [← he]
  apply hs
  exact PiNat.mem_cylinder_iff.mpr fun i hi =>
    (history_eq_history_iff.mp hy i hi).trans (PiNat.mem_cylinder_iff.mp hz i hi)

/-! ### Quasistrategies and the marked game -/

private abbrev Quasi (S T : Arena E) (p : ℕ) : Prop :=
  (∀ h, S.moves h ⊆ T.moves h) ∧ ∀ h : List E, h.length % 2 ≠ p → S.moves h = T.moves h

private theorem quasi_self (T : Arena E) (p : ℕ) : Quasi T T p :=
  ⟨fun _ => Subset.rfl, fun _ _ => rfl⟩

private theorem quasi_safe (T : Arena E) (D : Set (List E)) {p : ℕ} (hp : p < 2) :
    Quasi (T.safe D p) T p := by
  refine ⟨fun h a ha => ?_, fun h hh => T.opponent_unrestricted D p (by omega)⟩
  rw [T.safe_moves] at ha
  exact ha.1

private def Arena.valid (T : Arena E) (h : List E) := ∃ x ∈ T.body, history x h.length = h

private def Arena.forcePrefix (T : Arena E) (t : List E) : Arena E where
  moves h := if hi : h.length < t.length then {t[h.length]} else T.moves h
  pruned h := by split <;> first | exact singleton_nonempty _ | exact T.pruned _

private theorem take_history_le (x : ℕ → E) {n m : ℕ} (hn : n ≤ m) :
    (history x m).take n = history x n := by
  apply List.ext_getElem
  · simp [length_history, hn]
  · intro i hi hj
    simp [history]

private theorem forced_hist (T : Arena E) {t : List E} {x : ℕ → E}
    (hx : x ∈ (T.forcePrefix t).body) : history x t.length = t := by
  apply List.ext_getElem
  · exact length_history _ _
  · intro i hi hj
    have hm := hx i
    simp only [Arena.forcePrefix, length_history, hj, ↓reduceDIte, mem_singleton_iff] at hm
    simpa [history] using hm

private theorem body_of_force (T : Arena E) {t : List E} (ht : T.valid t) {x : ℕ → E}
    (hx : x ∈ (T.forcePrefix t).body) : x ∈ T.body := by
  obtain ⟨z, hz, he⟩ := ht
  have eqt := (forced_hist T hx).trans he.symm
  intro i
  by_cases hi : i < t.length
  · rw [history_eq_history_iff.mp eqt i hi, history_eq_of_le hi.le eqt]
    exact hz i
  · simpa [Arena.forcePrefix, length_history, hi] using hx i

private abbrev Label (A : Type*) := Option (Arena A ⊕ List A)
private abbrev Mark (A : Type*) := A × Label A
private def blank (a : E) : Mark E := (a, none)

/-- The opening move announces a pruned restriction on the first player’s own future choices. -/
private def rootOK (T : Arena E) (u : Mark E) : Prop :=
  u.1 ∈ T.moves [] ∧ ∃ Q, u.2 = some (.inl Q) ∧ Quasi Q (T.tail u.1) 1

/-- The reply either confines play to an avoiding arena
or commits both players to a finite witness. -/
private def replyOK (D : E → Set (List E)) (u v : Mark E) : Prop :=
  ∃ Q, u.2 = some (.inl Q) ∧ match v.2 with
    | some (.inl R) => Quasi R Q 0 ∧ v.1 ∈ R.moves [] ∧ ∀ x ∈ R.body, ∀ n, history x n ∉ D u.1
    | some (.inr t) => Q.valid (v.1 :: t) ∧ v.1 :: t ∈ D u.1
    | none => False

private def afterReply (T : Arena E) (u v : Mark E) : Arena E :=
  match v.2 with
  | some (.inl R) => R.tail v.1
  | some (.inr t) => ((T.tail u.1).tail v.1).forcePrefix t
  | none => (T.tail u.1).tail v.1

private theorem reply_exists (T : Arena E) (D : E → Set (List E)) (hnil : ∀ a, [] ∉ D a)
    {u : Mark E} (hu : rootOK T u) : ∃ v, replyOK D u v := by
  classical
  obtain ⟨_, Q, hQ, _⟩ := hu
  by_cases h : ∃ t ∈ D u.1, Q.valid t
  · obtain ⟨(_ | ⟨b, t⟩), hb, hv⟩ := h
    · exact (hnil _ hb).elim
    · exact ⟨(b, some (.inr t)), Q, hQ, hv, hb⟩
  · refine ⟨((Q.pruned []).choose, some (.inl Q)), Q, hQ, quasi_self Q 0,
      (Q.pruned []).choose_spec, fun x hx n hd => ?_⟩
    exact h ⟨history x n, hd, x, hx, by rw [length_history]⟩

private def markedMoves (T : Arena E) (D : E → Set (List E)) : List (Mark E) → Set (Mark E)
  | [] => {u | rootOK T u}
  | [u] => {v | rootOK T u → replyOK D u v}
  | u :: v :: h => {b | b.2 = none ∧ b.1 ∈ (afterReply T u v).moves (h.map Prod.fst)}

private def markedArena (T : Arena E) (D : E → Set (List E)) (hnil : ∀ a, [] ∉ D a) :
    Arena (Mark E) where
  moves := markedMoves T D
  pruned h := by
    obtain ⟨a, ha⟩ := T.pruned []
    rcases h with _ | ⟨u, _ | ⟨v, h⟩⟩
    · exact ⟨(a, some (.inl (T.tail a))), ha, T.tail a, rfl, quasi_self _ 1⟩
    · by_cases hu : rootOK T u
      · obtain ⟨v, hv⟩ := reply_exists T D hnil hu
        exact ⟨v, fun _ => hv⟩
      · exact ⟨blank a, fun h => (hu h).elim⟩
    · obtain ⟨b, hb⟩ := (afterReply T u v).pruned (h.map Prod.fst)
      exact ⟨blank b, rfl, hb⟩

private theorem marked_body {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    (y : ℕ → Mark E) : y ∈ (markedArena T D hnil).body ↔
    rootOK T (y 0) ∧ replyOK D (y 0) (y 1) ∧ (∀ i, (y (i + 2)).2 = none) ∧
    (fun i => (y (i + 2)).1) ∈ (afterReply T (y 0) (y 1)).body := by
  have hhist (i : ℕ) : history y (i + 2) = y 0 :: y 1 :: history (fun n => y (n + 2)) i := by
    rw [history_tail, history_tail]
  have hm (i : ℕ) : (history (fun n => y (n + 2)) i).map Prod.fst =
      history (fun n => (y (n + 2)).1) i := by
    simp [history, Function.comp_def]
  have h0 : history y 0 = [] := rfl
  have h1 : history y 1 = [y 0] := by rw [history_tail]; rfl
  constructor
  · intro h
    have hu : rootOK T (y 0) := by
      simpa only [h0, markedArena, markedMoves, mem_ofPred_eq] using h 0
    have hv := h 1
    rw [h1] at hv
    have ht (i : ℕ) := h (i + 2)
    simp only [hhist, markedArena, markedMoves, mem_ofPred_eq, hm] at ht
    exact ⟨hu, hv hu, fun i => (ht i).1, fun i => (ht i).2⟩
  · rintro ⟨hu, hv, hb, ht⟩ (_ | _ | i)
    · rwa [h0]
    · rw [h1]; exact fun _ => hv
    · simpa only [hhist, markedArena, markedMoves, mem_ofPred_eq, hm] using And.intro (hb i) (ht i)

private theorem valid_cons {T : Arena E} {b : E} {h : List E} (hh : T.valid (b::h)) :
    b ∈ T.moves [] ∧ (T.tail b).valid h := by
  obtain ⟨z, hz, he⟩ := hh
  rw [List.length_cons, history_tail] at he
  have htail := (List.cons.inj he).2
  have hzero := (List.cons.inj he).1
  subst b
  have hb := (body_iff_tail _ _).mp hz
  exact ⟨hb.1, _, hb.2, htail⟩

private theorem body_mono {S T : Arena E} (h : ∀ g, S.moves g ⊆ T.moves g) {x : ℕ → E}
    (hx : x ∈ S.body) : x ∈ T.body := fun n => h _ (hx n)

private theorem marked_proj {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    {y : ℕ → Mark E} (hy : y ∈ (markedArena T D hnil).body) : (fun i => (y i).1) ∈ T.body := by
  obtain ⟨⟨ha, Q, eQ, qQ⟩, ⟨Q', eQ', hr⟩, _, htail⟩ := (marked_body y).mp hy
  have e : Q' = Q := by simpa [eQ] using eQ'.symm
  subst Q'
  apply (body_iff_tail _ _).mpr
  refine ⟨ha, ?_⟩
  rcases hv : (y 1).2 with _ | (R | t) <;> simp only [hv] at hr
  · obtain ⟨qR, hb, _⟩ := hr
    have h₂ : (fun i => (y (i + 2)).1) ∈ (R.tail (y 1).1).body := by
      simpa [afterReply, hv] using htail
    exact body_mono qQ.1 (body_mono qR.1 ((body_iff_tail R _).mpr ⟨hb, h₂⟩))
  · obtain ⟨hz, -⟩ := hr
    obtain ⟨b, hb, he⟩ := hz
    have hvT := valid_cons (T := T.tail (y 0).1) ⟨b, body_mono qQ.1 hb, he⟩
    apply (body_iff_tail _ _).mpr
    refine ⟨hvT.1, body_of_force _ hvT.2 ?_⟩
    simpa [afterReply, hv] using htail

private def rootTargets (T : Arena E) (U : Set T.body) (a : E) : Set (List E) :=
  {g | g ≠ [] ∧ a :: g ∈ certifies T U}

private theorem rootTargets_nil (T : Arena E) (U : Set T.body) (a : E) : [] ∉ rootTargets T U a :=
  fun h => h.1 rfl

private theorem rootTargets_spec [TopologicalSpace E] [DiscreteTopology E] {T : Arena E}
    {U : Set T.body} (ho : IsOpen U) (x : T.body) :
    x ∈ U ↔ ∃ n, history (fun j => x.val (j + 1)) n ∈ rootTargets T U (x.val 0) := by
  constructor
  · intro hx
    obtain ⟨m, hm⟩ := (certified_iff T ho x).mp hx
    refine ⟨m + 1, ?_, ?_⟩
    · exact List.ne_nil_of_length_pos (by rw [length_history]; omega)
    · rw [← history_tail]; intro y hy
      apply hm y
      rw [length_history] at hy ⊢
      exact history_eq_of_le (by omega) hy
  · rintro ⟨n, _, hn⟩
    rw [← history_tail] at hn
    exact hn x (by rw [length_history])

private def flagged {E : Type*} (v : Mark E) : Prop := ∃ t, v.2 = some (.inr t)

private theorem payoff_flagged [TopologicalSpace E] [DiscreteTopology E] {T : Arena E}
    {U : Set T.body} (ho : IsOpen U) {y : ℕ → Mark E}
    (hy : y ∈ (markedArena T (rootTargets T U) (rootTargets_nil T U)).body) :
    (⟨fun i => (y i).1, marked_proj hy⟩ : T.body) ∈ U ↔ flagged (y 1) := by
  rw [rootTargets_spec ho]
  obtain ⟨_, ⟨Q, -, hr⟩, _, ht⟩ := (marked_body y).mp hy
  rcases hv : (y 1).2 with _ | (R | t) <;> simp only [hv] at hr
  · obtain ⟨_, hb, hout⟩ := hr
    have h₂ : (fun i => (y (i + 2)).1) ∈ (R.tail (y 1).1).body := by simpa [afterReply, hv] using ht
    refine iff_of_false (fun ⟨n, hn⟩ => hout _ ((body_iff_tail R _).mpr ⟨hb, h₂⟩) n hn) ?_
    simp [flagged, hv]
  · obtain ⟨_, hcert⟩ := hr
    have h₂ : (fun i => (y (i + 2)).1) ∈ (((T.tail (y 0).1).tail (y 1).1).forcePrefix t).body := by
      simpa [afterReply, hv] using ht
    refine iff_of_true ⟨t.length + 1, ?_⟩ ⟨t, hv⟩
    change history (fun j => (y (j + 1)).1) (t.length + 1) ∈ _
    rw [history_tail, forced_hist _ h₂]
    exact hcert

private theorem history_add (x : ℕ → E) (j n : ℕ) :
    history x (j + n) = history x j ++ history (fun i => x (j + i)) n := by
  induction n with
  | zero => simp [history]
  | succ n ih => rw [← Nat.add_assoc, history_succ, ih, history_succ, List.append_assoc]

/-! ### Strategy changes at the first exit and the first target -/

private def firstAt (P : List E → Prop) (h : List E) : Option ℕ := by
  classical
  exact if ex : ∃ i, i ≤ h.length ∧ P (h.take i) then some (Nat.find ex) else none

private theorem firstAt_none {P : List E → Prop} {x : ℕ → E} {n : ℕ}
    (hn : ∀ j ≤ n, ¬ P (history x j)) : firstAt P (history x n) = none := by
  classical
  simp only [firstAt, length_history]
  split
  · next h => obtain ⟨j, hj, hp⟩ := h; exact (hn j hj (take_history_le x hj ▸ hp)).elim
  · rfl

private theorem firstAt_some {P : List E → Prop} {x : ℕ → E} {n j : ℕ} (hj : j ≤ n)
    (hp : P (history x j)) (hmin : ∀ i < j, ¬ P (history x i)) :
    firstAt P (history x n) = some j := by
  classical
  simp only [firstAt, length_history]
  split
  · next ex =>
      congr 1
      apply le_antisymm (Nat.find_min' ex ⟨hj, by rwa [take_history_le x hj]⟩)
      by_contra! hl
      obtain ⟨hn, hh⟩ := Nat.find_spec ex
      exact hmin _ hl (take_history_le x hn ▸ hh)
  · next h => exact (h ⟨j, hj, by rwa [take_history_le x hj]⟩).elim

private def Arena.drive [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) (D : Set (List E)) (op : ℕ) (g : List E) : List E → E := by
  classical
  exact if hn : ¬ T.canAvoid D op g then (T.force_of_not_canAvoid D op g hn).choose
    else fun h => ((T.sub g).pruned h).choose

private theorem Arena.drive_legal [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) (D : Set (List E)) (op : ℕ) (g : List E) : (T.sub g).legal (T.drive D op g) := by
  classical
  unfold drive; split
  · next hn => exact (T.force_of_not_canAvoid D op g hn).choose_spec.1
  · exact fun h => ((T.sub g).pruned h).choose_spec

private theorem Arena.drive_hits [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (T : Arena E) (D : Set (List E)) (op : ℕ) (g : List E) (hn : ¬ T.canAvoid D op g)
    (x : (T.sub g).body) (hf : Follows ((op + g.length + 1) % 2) (T.drive D op g) x) :
    reaches D g x := by
  classical
  exact (T.force_of_not_canAvoid D op g hn).choose_spec.2 x (by simpa [drive, hn] using hf)

/-- Follow the safe strategy, then drive from the first lost avoidance position,
then resume at the first hit. -/
private def routed [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (H : Arena E) (D : Set (List E)) (op : ℕ) (stay : List E → E)
    (resume : List E → List E → E) (h : List E) : E :=
  match firstAt (· ∈ D) h with
  | some j => resume (h.take j) h
  | none => match firstAt (fun g => ¬ H.canAvoid D op g) h with
    | some j => H.drive D op (h.take j) (h.drop j)
    | none => stay h

private theorem routed_congr [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    (H : Arena E) (D : Set (List E)) (op : ℕ) {a b : List E → E} {u v : List E → List E → E}
    {h : List E} (ha : a h = b h) (hu : ∀ t, u t h = v t h) :
    routed H D op a u h = routed H D op b v h := by
  simp only [routed]; split <;> first | apply hu | split <;> first | rfl | exact ha

private theorem valid_of_prefix (T : Arena E) (x : ℕ → E) {n : ℕ}
    (hn : ∀ i < n, x i ∈ T.moves (history x i)) : T.valid (history x n) := by
  refine ⟨(T.decode x).val, (T.decode x).prop, ?_⟩
  rw [length_history, history_eq_history_iff]
  change ∀ i < n, act T.repair x i = x i
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    rw [act_eq, history_eq_history_iff.mpr fun j hj => ih j hj (hj.trans hi)]
    exact T.repair_eq (hn i hi)

section Route

variable [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
variable {H B : Arena E} {D : Set (List E)} {p : ℕ} {stay : List E → E}
  {resume : List E → List E → E}

private theorem route_before (hstay : (H.safe D (1 - p)).legal stay) (h : List E)
    (hn : firstAt (· ∈ D) h = none) : routed H D (1 - p) stay resume h ∈ H.moves h := by
  simp only [routed, hn]; split
  · next j _ => simpa [Arena.sub] using H.drive_legal D (1 - p) (h.take j) (h.drop j)
  · have hs := hstay h; rw [H.safe_moves] at hs; exact hs.1

private theorem route_legal (qH : Quasi H B p) (hstay : (H.safe D (1 - p)).legal stay)
    (hres : ∀ t, B.legal (resume t)) : B.legal (routed H D (1 - p) stay resume) := by
  intro h
  cases eq : firstAt (· ∈ D) h with
  | none => exact qH.1 _ (route_before hstay _ eq)
  | some j => simpa only [routed, eq] using hres (h.take j) h

/-- A consistent run stays in the safe arena forever or reaches a witness
and uses its continuation. -/
private theorem route_partition (hp : p < 2) (qH : Quasi H B p)
    (hstay : (H.safe D (1 - p)).legal stay)
    {x : ℕ → E} (hx : x ∈ B.body) (hf : Follows p (routed H D (1 - p) stay resume) x) :
    (H.canAvoid D (1 - p) [] ∧ x ∈ (H.safe D (1 - p)).body ∧ Follows p stay x) ∨
    (∃ n, history x n ∈ D ∧ H.valid (history x n) ∧
      ∀ i, n ≤ i → i % 2 = p → x i = resume (history x n) (history x i)) := by
  classical
  have before (i : ℕ) (h : ∀ t ≤ i, history x t ∉ D) : x i ∈ H.moves (history x i) := by
    by_cases hturn : i % 2 = p
    · rw [hf i hturn]; exact route_before hstay _ (firstAt_none h)
    · rw [qH.2 _ (by simpa [length_history] using hturn)]; exact hx i
  by_cases ex : ∃ n, history x n ∈ D
  · right
    let n := Nat.find ex
    have hmin (i : ℕ) (hi : i < n) : history x i ∉ D := Nat.find_min ex hi
    refine ⟨n, Nat.find_spec ex, valid_of_prefix H x
      (fun i hi => before i (fun t ht => hmin t (ht.trans_lt hi))), ?_⟩
    intro i hi hturn
    rw [hf i hturn]
    simp only [routed, firstAt_some hi (Nat.find_spec ex) hmin, take_history_le x hi]
  · left
    have noD (n : ℕ) : firstAt (· ∈ D) (history x n) = none :=
      firstAt_none (fun j _ hj => ex ⟨j, hj⟩)
    have inH (i : ℕ) := before i (fun j _ hj => ex ⟨j, hj⟩)
    have good (i : ℕ) : H.canAvoid D (1 - p) (history x i) := by
      by_contra bad
      have fail : ∃ j, ¬ H.canAvoid D (1 - p) (history x j) := ⟨i, bad⟩
      let m := Nat.find fail
      have hm : ¬ H.canAvoid D (1 - p) (history x m) := Nat.find_spec fail
      let z : (H.sub (history x m)).body :=
        ⟨fun n => x (m + n), fun n => by simpa [Arena.sub, history_add x m n] using inH (m + n)⟩
      obtain ⟨n, hn⟩ := H.drive_hits D (1 - p) _ hm z (by
        intro n hn
        change x (m + n) = _
        rw [length_history] at hn
        rw [hf (m + n) (by omega)]
        simp only [routed, noD, firstAt_some (P := fun g => ¬ H.canAvoid D (1 - p) g)
          (Nat.le_add_right m n) hm (fun j hj => Nat.find_min fail hj),
          take_history_le x (Nat.le_add_right m n)]
        congr 1
        rw [history_add x m n]
        simp [length_history, z])
      exact ex ⟨m + n, by simpa [history_add x m n, z] using hn⟩
    have fol : Follows p stay x := by
      intro i hi
      rw [hf i hi, routed, noD, firstAt_none (P := fun g => ¬ H.canAvoid D (1 - p) g)
        (fun j _ => not_not_intro (good j))]
    refine ⟨by simpa [history] using good 0, fun i => ?_, fol⟩
    rw [H.safe_moves]
    exact ⟨inH i, fun _ => history_succ x i ▸ good (i + 1)⟩

end Route

/-! ### Lifting complete plays -/

private def later (s : List (Mark E) → Mark E) (u v : Mark E) (h : List E) :=
  s (u :: v :: h.map blank)

private theorem later_ok {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    {s : List (Mark E) → Mark E} (hs : (markedArena T D hnil).legal s) (u v : Mark E) (h : List E) :
    (later s u v h).2 = none ∧ (later s u v h).1 ∈ (afterReply T u v).moves h := by
  have := hs (u :: v :: h.map blank)
  simpa [later, markedArena, markedMoves, List.map_map, blank, Function.comp_def] using this

private def decorate (u v : Mark E) (x : ℕ → E) : ℕ → Mark E :=
  Stream'.cons u (Stream'.cons v (fun i => blank (x (i + 1))))

private theorem follows_decorate {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    {s : List (Mark E) → Mark E} (hs : (markedArena T D hnil).legal s) {p : ℕ} {u v : Mark E}
    {x : ℕ → E} (h₀ : p = 0 → u = s []) (h₁ : p = 1 → v = s [u])
    (hc : ∀ i, i % 2 = p → x (i + 1) = (later s u v (history (fun n => x (n + 1)) i)).1) :
    Follows p s (decorate u v x) := by
  rintro (_ | _ | i) hi
  · exact h₀ (by omega)
  · exact h₁ (by omega)
  · rw [history_tail, history_tail]
    have hh : history (fun j => blank (x ((j + 1)))) i =
        (history (fun j => x (j + 1)) i).map blank := by
      simp [history, Function.comp_def]
    change blank (x (i + 1)) = s (u :: v :: history (fun j => blank (x (j + 1))) i)
    rw [hh]
    exact Prod.ext (hc _ (by omega)) (later_ok hs u v _).1.symm

private theorem force_agrees {t : List E} {x : ℕ → E} (ht : history x t.length = t)
    (i : ℕ) (hi : i < t.length) : x i = t[i] := by
  have h := congrArg (fun l => l[i]?) ht
  simpa [getElem?_history hi, hi] using h

private theorem force_body_of_hist (T : Arena E) {t : List E} {x : ℕ → E} (hx : x ∈ T.body)
    (ht : history x t.length = t) : x ∈ (T.forcePrefix t).body := by
  intro i
  by_cases hi : i < t.length
  · simpa [Arena.forcePrefix, length_history, hi] using force_agrees ht i hi
  · simpa [Arena.forcePrefix, length_history, hi] using hx i

private abbrev HasLift (T : Arena E) (D : E → Set (List E)) (hnil : ∀ a, [] ∉ D a) (p : ℕ)
    (s : List (Mark E) → Mark E) (a : E) (x : ℕ → E) :=
  ∃ y ∈ (markedArena T D hnil).body, Follows p s y ∧ (fun i => (y i).1) = Stream'.cons a x

private theorem lift_of_later {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    {s : List (Mark E) → Mark E} (hs : (markedArena T D hnil).legal s) {p : ℕ} {u v : Mark E}
    {x : ℕ → E} (hu : rootOK T u) (hv : replyOK D u v) (hb : v.1 = x 0)
    (h₀ : p = 0 → u = s []) (h₁ : p = 1 → v = s [u])
    (ht : (fun i => x (i + 1)) ∈ (afterReply T u v).body)
    (hc : ∀ i, i % 2 = p → x (i + 1) = (later s u v (history (fun n => x (n + 1)) i)).1) :
    HasLift T D hnil p s u.1 x := by
  refine ⟨decorate u v x, (marked_body _).mpr ⟨hu, hv, fun _ => rfl, ht⟩,
    follows_decorate hs h₀ h₁ hc, ?_⟩
  funext i
  rcases i with _ | _ | i
  · rfl
  · exact hb
  · rfl

private theorem lift_committed {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    {s : List (Mark E) → Mark E} (hs : (markedArena T D hnil).legal s) {p : ℕ} {u v : Mark E}
    {x : ℕ → E} {t : List E} (hu : rootOK T u) (hv : replyOK D u v)
    (tag : v.2 = some (.inr t)) (hb : v.1 = x 0) (hx : x ∈ (T.tail u.1).body)
    (h₀ : p = 0 → u = s []) (h₁ : p = 1 → v = s [u])
    (ht : history (fun i => x (i + 1)) t.length = t)
    (hc : ∀ i, t.length ≤ i → i % 2 = p →
      x (i + 1) = (later s u v (history (fun n => x (n + 1)) i)).1) :
    HasLift T D hnil p s u.1 x := by
  apply lift_of_later hs hu hv hb h₀ h₁
  · rw [afterReply, tag, hb]
    exact force_body_of_hist _ ((body_iff_tail _ _).mp hx).2 ht
  · intro i hi
    by_cases h : t.length ≤ i
    · exact hc i h hi
    · have hmov := (later_ok hs u v (history (fun n => x (n + 1)) i)).2
      simp [afterReply, tag, Arena.forcePrefix, length_history, Nat.lt_of_not_ge h] at hmov
      exact (force_agrees ht i (by omega)).trans hmov.symm

/-! ### Transfer for the two players -/

private def rootQ (T : Arena E) (u : Mark E) : Arena E :=
  match u.2 with
  | some (.inl Q) => Q
  | _ => T.tail u.1

private theorem rootQ_spec {T : Arena E} {u : Mark E} (hu : rootOK T u) :
    u.2 = some (.inl (rootQ T u)) ∧ Quasi (rootQ T u) (T.tail u.1) 1 := by
  obtain ⟨_, Q, hQ, hq⟩ := hu
  simpa only [rootQ, hQ, true_and] using hq

private def mimic (s : List (Mark E) → Mark E) (u : Mark E) (tag : Label E) (b₀ : E) : List E → E
  | [] => b₀
  | b :: h => (later s u (b, tag) h).1

private def guarded (T : Arena E) (s : List E → E) (h : List E) := T.repair h (s h)

private theorem guarded_legal (T : Arena E) (s : List E → E) : T.legal (guarded T s) :=
  fun h => T.repair_mem h _

/-- Transfer the first player’s continuation on the announced arena. -/
private def iTail [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E)) (u : Mark E) (s : List (Mark E) → Mark E) : List E → E :=
  let Q := rootQ T u
  let R := Q.safe (D u.1) 0
  let stay := guarded R (mimic s u (some (.inl R)) u.1)
  let resume (q : List E) := guarded (T.tail u.1) (mimic s u (some (.inr q.tail)) u.1)
  routed Q (D u.1) 0 stay resume

private theorem iTail_legal [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E)) {u : Mark E} (hu : rootOK T u) (s : List (Mark E) → Mark E) :
    (T.tail u.1).legal (iTail T D u s) := by
  unfold iTail
  apply route_legal (D := D u.1) (rootQ_spec hu).2
  · exact guarded_legal _ _
  · intro q; exact guarded_legal _ _

private theorem iTail_lift [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] {T : Arena E}
    {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a} {s : List (Mark E) → Mark E}
    (hs : (markedArena T D hnil).legal s) {u : Mark E} (hu : rootOK T u) (h₀ : u = s [])
    {x : ℕ → E} (hx : x ∈ (T.tail u.1).body) (hf : Follows 1 (iTail T D u s) x) :
    HasLift T D hnil 0 s u.1 x := by
  let Q := rootQ T u
  let R := Q.safe (D u.1) 0
  obtain ⟨eqQ, hQ⟩ := rootQ_spec hu
  let stay := guarded R (mimic s u (some (.inl R)) u.1)
  let resume (q : List E) := guarded (T.tail u.1) (mimic s u (some (.inr q.tail)) u.1)
  rcases route_partition (by decide : 1 < 2) hQ (guarded_legal _ _) (resume := resume) hx (show
      Follows 1 (routed Q (D u.1) 0 stay resume) x from hf) with hh | ⟨n, hd, hvq, hpost⟩
  · obtain ⟨havoid, hR, hstay⟩ := hh
    have htail := (body_iff_tail R x).mp hR
    let v : Mark E := (x 0, some (.inl R))
    have hv : replyOK D u v := ⟨Q, eqQ, quasi_safe _ _ (by decide : 0 < 2), htail.1,
      fun _ hy => Q.avoids_on_safe _ 0 havoid hy⟩
    apply lift_of_later hs hu hv rfl (fun _ => h₀) (by omega) htail.2
    intro i hi
    have hs' := hstay (i + 1) (by omega)
    rw [history_tail] at hs'
    exact hs'.trans (R.repair_eq (later_ok hs u v _).2)
  · cases n with
    | zero => exact (hnil _ (by simpa [history] using hd)).elim
    | succ m =>
      let t := history (fun j => x (j + 1)) m
      let v : Mark E := (x 0, some (.inr t))
      rw [history_tail] at hd hvq hpost
      have hv : replyOK D u v := ⟨Q, eqQ, hvq, hd⟩
      have ht : history (fun j => x (j + 1)) t.length = t := by simp [t, length_history]
      apply lift_committed hs hu hv rfl rfl hx (fun _ => h₀) (by omega) ht
      intro i hle hi
      have hlen : t.length = m := length_history _ _
      have hp := hpost (i + 1) (by omega) (by omega)
      rw [history_tail] at hp
      let g := history (fun j => x (j + 1)) i
      have hm := (later_ok hs u v g).2
      have hm' : (later s u v g).1 ∈ (T.tail u.1).moves (x 0 :: g) := by
        simpa [v, afterReply, Arena.forcePrefix, g, length_history,
          Nat.not_lt.mpr hle, Arena.tail] using hm
      exact hp.trans ((T.tail u.1).repair_eq hm')

/-- Finite positions the second player can be induced to announce by some legal opening. -/
private def commitments (T : Arena E) (D : E → Set (List E)) (a : E) (row : Mark E → Mark E) :
    Set (List E) := {q | ∃ u, u.1 = a ∧ rootOK T u ∧ replyOK D u (row u) ∧
      ∃ t, (row u).2 = some (.inr t) ∧ q = (row u).1 :: t}

private def witnessMark (T : Arena E) (D : E → Set (List E)) (a : E) (row : Mark E → Mark E)
    (q : List E) : Mark E := by
  classical
  exact if h : q ∈ commitments T D a row then h.choose else blank a

private theorem witnessMark_spec {T : Arena E} {D : E → Set (List E)} {a : E}
    {row : Mark E → Mark E}
    {q : List E} (hq : q ∈ commitments T D a row) :
    let u := witnessMark T D a row q
    u.1 = a ∧ rootOK T u ∧ replyOK D u (row u) ∧
      ∃ t, (row u).2 = some (.inr t) ∧ q = (row u).1 :: t := by
  classical
  simpa [witnessMark, hq] using hq.choose_spec

/-- Test the second player’s reply against the arena avoiding all inducible commitments. -/
private def iiTail [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E)) (a : E) (row : Mark E → Mark E) (s : List (Mark E) → Mark E)
    : List E → E :=
  let H := T.tail a
  let V := commitments T D a row
  let Q := H.safe V 1
  let u : Mark E := (a, some (.inl Q))
  let v := row u
  let stay := guarded Q (mimic s u v.2 v.1)
  let resume (q : List E) :=
    let m := witnessMark T D a row q
    guarded H (mimic s m (row m).2 (row m).1)
  routed H V 1 stay resume

private theorem iiTail_legal [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E)) (a : E) (row : Mark E → Mark E) (s : List (Mark E) → Mark E) :
    (T.tail a).legal (iiTail T D a row s) := by
  unfold iiTail
  apply route_legal (D := commitments T D a row) (quasi_self _ 0)
  · exact guarded_legal _ _
  · intro q; exact guarded_legal _ _

private theorem iiTail_lift [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] {T : Arena E}
    {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a} {s : List (Mark E) → Mark E}
    (hs : (markedArena T D hnil).legal s) {a : E} (ha : a ∈ T.moves [])
    {x : ℕ → E} (hx : x ∈ (T.tail a).body)
    (hf : Follows 0 (iiTail T D a (fun u => s [u]) s) x) : HasLift T D hnil 1 s a x := by
  let row (u : Mark E) := s [u]
  let H := T.tail a
  let V := commitments T D a row
  let Q := H.safe V 1
  let u : Mark E := (a, some (.inl Q))
  let v := row u
  let stay := guarded Q (mimic s u v.2 v.1)
  let resume (q : List E) :=
    let m := witnessMark T D a row q
    guarded H (mimic s m (row m).2 (row m).1)
  rcases route_partition (by decide : 0 < 2) (quasi_self H 0) (guarded_legal _ _)
      (resume := resume) hx
      (show Follows 0 (routed H V 1 stay resume) x from hf) with hh | ⟨n, hd, _, hpost⟩
  · obtain ⟨havoid, hQ, hstay⟩ := hh
    have hu : rootOK T u := ⟨ha, Q, rfl, quasi_safe H V (by decide : 1 < 2)⟩
    have hv : replyOK D u v := hs [u] hu
    obtain ⟨Q', he, hr⟩ := (show replyOK D u v from hs [u] hu)
    have e : Q = Q' := by simpa [u] using he
    subst Q'
    rcases tag : v.2 with _ | (R | t) <;> simp only [tag] at hr
    · obtain ⟨qR, hb, _⟩ := hr
      have eqb : x 0 = v.1 := (hstay 0 rfl).trans (Q.repair_eq (qR.1 [] hb))
      let g (i : ℕ) := history (fun j => x (j + 1)) i
      have hm (i : ℕ) : (later s u v (g i)).1 ∈ R.moves (v.1 :: g i) := by
        simpa [afterReply, tag, Arena.tail] using (later_ok hs u v (g i)).2
      have follows (i : ℕ) (hi : i % 2 = 1) : x (i + 1) = (later s u v (g i)).1 := by
        have hp := hstay (i + 1) (by omega)
        rw [history_tail, eqb] at hp
        exact hp.trans (Q.repair_eq (qR.1 _ (hm i)))
      apply lift_of_later hs hu hv eqb.symm (by omega) (fun _ => rfl) _ follows
      intro i
      change x (i + 1) ∈ (afterReply T u v).moves (g i)
      simp only [afterReply, tag, Arena.tail]
      by_cases hi : i % 2 = 1
      · rw [follows i hi]; exact hm i
      · rw [qR.2 _ (by simp [g, length_history]; omega), ← eqb, ← history_tail]; exact hQ (i + 1)
    · obtain ⟨⟨y, hy, hp⟩, _⟩ := hr
      have hin : v.1 :: t ∈ V := ⟨u, rfl, hu, hv, t, tag, rfl⟩
      exact (H.avoids_on_safe V 1 havoid hy _ (hp ▸ hin)).elim
  · let q := history x n
    let m := witnessMark T D a row q
    let w := row m
    obtain ⟨ema, hm, hw, t, htag, he⟩ := witnessMark_spec hd
    change m.1 = a at ema
    change q = w.1 :: t at he
    change w.2 = some (.inr t) at htag
    have hn : n = t.length + 1 := by simpa [q, length_history] using congrArg List.length he
    subst n
    change history x (t.length + 1) = w.1 :: t at he
    rw [history_tail] at he
    obtain ⟨eqb, ht⟩ := List.cons.inj he
    rw [← ema] at hx ⊢
    apply lift_committed hs hm hw htag eqb.symm hx (by omega) (fun _ => rfl) ht
    intro i hle hi
    have hp := hpost (i + 1) (by omega) (by omega)
    change x (i + 1) = resume q (history x (i + 1)) at hp
    rw [history_tail x i, eqb] at hp
    let g := history (fun j => x (j + 1)) i
    have hem := (later_ok hs m w g).2
    have hm' : (later s m w g).1 ∈ H.moves (w.1 :: g) := by
      simpa [H, afterReply, htag, Arena.forcePrefix, g, length_history,
        Nat.not_lt.mpr hle, Arena.tail, ema] using hem
    exact hp.trans (H.repair_eq hm')

private def track (T : Arena E) (x : T.body) (p : ℕ) : Arena E := by
  classical
  exact ⟨fun h => if h = history x h.length ∧ h.length % 2 = p then {x.val h.length} else T.moves h,
    fun h => by split <;> first | exact singleton_nonempty _ | exact T.pruned _⟩

private theorem track_quasi (T : Arena E) (x : T.body) (p : ℕ) : Quasi (track T x p) T p := by
  classical
  constructor
  · intro h a ha
    simp only [track] at ha
    split at ha
    · next ht =>
      obtain rfl : a = x.val h.length := ha
      exact (congrArg (fun t => x.val h.length ∈ T.moves t) ht.1).mpr (x.prop _)
    · exact ha
  · intro h hh; simp [track, hh]

private theorem track_mem (T : Arena E) (x : T.body) (p : ℕ) : x.val ∈ (track T x p).body := by
  classical
  intro i
  by_cases h : i % 2 = p <;> simp [track, length_history, h, x.prop i]

private theorem track_follows (T : Arena E) (x : T.body) (p : ℕ) {y : ℕ → E}
    (hy : y ∈ (track T x p).body) {i : ℕ} (hi : i % 2 = p) (hh : history y i = history x i) :
    y i = x.val i := by
  classical
  have h := hy i
  simpa [track, length_history, hi, hh] using h

private theorem marked_surj {T : Arena E} {D : E → Set (List E)} {hnil : ∀ a, [] ∉ D a}
    (x : T.body) : ∃ y ∈ (markedArena T D hnil).body, (fun i => (y i).1) = x.val := by
  classical
  let H := T.tail (x.val 0)
  obtain ⟨ha, hz⟩ := (body_iff_tail T x.val).mp x.prop
  let z : H.body := ⟨fun i => x.val (i + 1), hz⟩
  let Q := track H z 1
  let zq : Q.body := ⟨z.val, track_mem _ _ _⟩
  let u : Mark E := (x.val 0, some (.inl Q))
  have hu : rootOK T u := ⟨ha, Q, rfl, track_quasi _ _ _⟩
  have finish (v : Mark E) (eqb : v.1 = z.val 0) (hv : replyOK D u v)
      (ht : (fun i => z.val (i + 1)) ∈ (afterReply T u v).body) : ∃ y ∈ (markedArena T D hnil).body,
      (fun i => (y i).1) = x.val := by
    refine ⟨decorate u v z, (marked_body _).mpr ⟨hu, hv, fun _ => rfl, ht⟩, ?_⟩
    funext i; rcases i with _ | _ | i
    · rfl
    · exact eqb
    · rfl
  by_cases ex : ∃ n, history z.val n ∈ D u.1
  · obtain ⟨(_ | n), hd⟩ := ex
    · exact (hnil _ hd).elim
    · let t := history (fun i => z.val (i + 1)) n
      have hvq : Q.valid (history z.val (n + 1)) := ⟨_, zq.prop, by rw [length_history]⟩
      rw [history_tail] at hvq hd
      apply finish (z.val 0, some (.inr t)) rfl ⟨Q, rfl, hvq, hd⟩
      exact force_body_of_hist _ ((body_iff_tail H z.val).mp z.prop).2 (by simp [t, length_history])
  · let R := track Q zq 0
    have hr : z.val ∈ R.body := track_mem _ zq _
    have eqz (y : ℕ → E) (hy : y ∈ R.body) : y = z.val := by
      funext i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hi : i % 2 = 0
        · exact track_follows Q zq 0 hy hi (history_eq_history_iff.mpr ih)
        · exact track_follows H z 1 (body_mono (track_quasi Q zq 0).1 hy) (by omega)
            (history_eq_history_iff.mpr ih)
    obtain ⟨hb, ht⟩ := (body_iff_tail R _).mp hr
    apply finish (z.val 0, some (.inl R)) rfl ⟨Q, rfl, track_quasi _ _ _, hb, ?_⟩ ht
    intro y hy n hn; exact ex ⟨n, eqz y hy ▸ hn⟩

/-! ### Coding the moves of an open-game refinement -/

/-- A game projection that reads one symbol per turn and may change the alphabet. -/
private structure Map0 {A B : Type*} (U : Arena B) (T : Arena A) where
  symbol : B → A
  strat : ℕ → (List B → B) → List A → A
  sc : ∀ p n s t, Agree List.length n s t → Agree List.length n (strat p s) (strat p t)
  pm : ∀ y ∈ U.body, symbol ∘ y ∈ T.body
  sm : ∀ p s, U.legal s → T.legal (strat p s)
  liftRun : ∀ p s, U.legal s → ∀ x ∈ T.body, Follows p (strat p s) x →
    ∃ y ∈ U.body, Follows p s y ∧ symbol ∘ y = x

private theorem mimic_eq {s t : List (Mark E) → Mark E} {n : ℕ} (hs : Agree List.length n s t)
    (u : Mark E) (tag : Label E) (b : E) (h : List E) (hl : h.length + 1 < n) :
    mimic s u tag b h = mimic t u tag b h := by
  cases h with
  | nil => rfl
  | cons a h => exact congrArg Prod.fst (hs (u :: (a, tag) :: h.map blank) (by simpa using hl))

private theorem iTail_eq [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    {s t : List (Mark E) → Mark E}
    {n : ℕ} (hs : Agree List.length n s t) (T : Arena E) (D : E → Set (List E))
    (u : Mark E) (h : List E)
    (hl : h.length + 1 < n) : iTail T D u s h = iTail T D u t h := by
  unfold iTail
  apply routed_congr
  · exact congrArg (((rootQ T u).safe (D u.1) 0).repair h) (mimic_eq hs _ _ _ _ hl)
  · intro q; exact congrArg ((T.tail u.1).repair h) (mimic_eq hs _ _ _ _ hl)

private theorem iiTail_eq [Nonempty E] [TopologicalSpace E] [DiscreteTopology E]
    {s t : List (Mark E) → Mark E}
    {n : ℕ} (hs : Agree List.length n s t) (T : Arena E) (D : E → Set (List E)) (a : E)
    (row : Mark E → Mark E) (h : List E) (hl : h.length + 1 < n) :
    iiTail T D a row s h = iiTail T D a row t h := by
  unfold iiTail
  apply routed_congr
  · exact congrArg (((T.tail a).safe (commitments T D a row) 1).repair h) (mimic_eq hs _ _ _ _ hl)
  · intro q; exact congrArg ((T.tail a).repair h) (mimic_eq hs _ _ _ _ hl)

private def pushMark [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E))
    (p : ℕ) (s : List (Mark E) → Mark E) : List E → E
  | [] => if p = 0 then (s []).1 else (T.pruned []).choose
  | a :: h =>
    if p = 0 then T.repair (a::h) (iTail T D (s []) s h) else iiTail T D a (fun u => s [u]) s h

private def markedMap [Nonempty E] [TopologicalSpace E] [DiscreteTopology E] (T : Arena E)
    (D : E → Set (List E)) (hnil : ∀ a, [] ∉ D a) : Map0 (markedArena T D hnil) T where
  symbol := Prod.fst
  strat := pushMark T D
  pm _ := marked_proj
  sc p n s t he h hh := by
    have hr : s [] = t [] := he [] (by simp; omega)
    cases h with
    | nil => simp [pushMark, hr]
    | cons a h =>
      simp only [List.length_cons] at hh
      have row : (fun u => s [u]) = (fun u => t [u]) := funext fun u => he [u] (by simp; omega)
      simp only [pushMark, hr, row, iTail_eq he T D (t []) h hh, iiTail_eq he T D a _ h hh]
  sm p s hs h := by
    rcases h with _ | ⟨a, h⟩ <;> simp only [pushMark] <;> split
    · exact (show rootOK T (s []) from hs []).1
    · exact (T.pruned []).choose_spec
    · exact T.repair_mem _ _
    · exact iiTail_legal T D a _ s h
  liftRun p s hs x hx hf := by
    obtain ⟨ha, ht⟩ := (body_iff_tail T x).mp hx
    obtain ⟨h₀, htail⟩ := (follows_tail _ _ _).mp hf
    have hη : Stream'.cons (x 0) (fun n => x (n + 1)) = x := funext fun i => by cases i <;> rfl
    change ∃ y ∈ _, Follows p s y ∧ (fun i => (y i).1) = x
    rcases p with _ | _ | p
    · have eqb : x 0 = (s []).1 := by simpa [pushMark] using h₀ rfl
      have hu : rootOK T (s []) := hs []
      rw [← hη, eqb]
      apply iTail_lift hs hu rfl (eqb ▸ ht)
      intro n hn
      exact (htail n (by simpa [flipTurn] using hn)).trans
        (T.repair_eq (eqb ▸ iTail_legal T D hu s _))
    · rw [← hη]; exact iiTail_lift hs ha ht htail
    · obtain ⟨y, hy, he⟩ := marked_surj (D := D) (hnil := hnil) ⟨x, hx⟩
      exact ⟨y, hy, fun n hn => by omega, he⟩

private def Map0.base {A B : Type*} {T : Arena A} {V : Arena B} (f : Map0 V T)
    (y : V.body) : T.body :=
  ⟨_, f.pm y y.prop⟩

private theorem Map0.cont {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [DiscreteTopology B]
    {T : Arena A} {V : Arena B} (f : Map0 V T) : Continuous f.base := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i =>
    continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_subtype_val)

private def Map0.trans {A B C : Type*} {T : Arena A} {U : Arena B} {V : Arena C}
    (f : Map0 V U) (g : Map0 U T) : Map0 V T where
  symbol := g.symbol ∘ f.symbol
  strat p := g.strat p ∘ f.strat p
  sc p n s t h := g.sc p n _ _ (f.sc p n s t h)
  pm y hy := g.pm _ (f.pm y hy)
  sm p s hs := g.sm _ _ (f.sm p s hs)
  liftRun p s hs x hx h := by
    obtain ⟨y, hy, hfy, rfl⟩ := g.liftRun p _ (f.sm p s hs) x hx h
    obtain ⟨z, hz, hfz, rfl⟩ := f.liftRun p s hs y hy hfy
    exact ⟨z, hz, hfz, rfl⟩

private def Map0.zero {T U : Arena E} (m : Map0 U T) : Cover 0 U T where
  proj := (m.symbol ∘ ·)
  strat := m.strat
  pc _ _ _ h i hi := congrArg m.symbol (h i hi)
  sc := m.sc
  pf _ _ hi := (Nat.not_lt_zero _ hi).elim
  sf _ _ _ hi := (Nat.not_lt_zero _ hi).elim
  fixed _ hi := (Nat.not_lt_zero _ hi).elim
  pm := m.pm
  sm := m.sm
  liftRun := m.liftRun

private theorem hist_map {A B : Type*} (f : A → B) (x : ℕ → A) (i : ℕ) :
    history (f ∘ x) i = (history x i).map f := by simp [history, Function.comp_def]

private def expandArena {A B : Type*} (T : Arena A) (enc : A → B) (dec : B → A) : Arena B where
  moves h := enc '' T.moves (h.map dec)
  pruned h := (T.pruned (h.map dec)).image enc

private def expandMap {A B : Type*} (T : Arena A) (enc : A → B) (dec : B → A)
    (he : Function.LeftInverse dec enc) :
    Map0 (expandArena T enc dec) T where
  symbol := dec
  strat _ s h := dec (s (h.map enc))
  sc _ n s t h g hg := congrArg dec (h (g.map enc) (by simpa using hg))
  pm x hx i := by
    obtain ⟨a, ha, hi⟩ := hx i
    simpa only [hist_map, Function.comp_apply, ← hi, he a] using ha
  sm _ s hs h := by
    obtain ⟨a, ha, heq⟩ := hs (h.map enc)
    simpa only [← heq, he a, List.map_map, he.comp_eq_id, List.map_id] using ha
  liftRun p s hs x hx hf := by
    refine ⟨enc ∘ x, fun i => ⟨x i, ?_, rfl⟩, fun i hi => ?_, funext fun i => he (x i)⟩
    · simpa only [hist_map, List.map_map, he.comp_eq_id, List.map_id] using hx i
    · rw [hist_map]
      obtain ⟨a, _, ha⟩ := hs ((history x i).map enc)
      change enc (x i) = _
      have h := hf i hi
      change x i = dec (s ((history x i).map enc)) at h
      rw [← ha, he a] at h
      exact (congrArg enc h).trans ha

private def reduceArena {A B : Type*} (T : Arena B) (enc : A → B)
    (hs : ∀ h b, b ∈ T.moves h → b ∈ range enc) : Arena A where
  moves g := enc ⁻¹' T.moves (g.map enc)
  pruned g := by
    obtain ⟨b, hb⟩ := T.pruned (g.map enc)
    obtain ⟨a, rfl⟩ := hs _ b hb
    exact ⟨a, hb⟩

private def reduceMap {A B : Type*} (T : Arena B) (enc : A → B) (dec : B → A)
    (he : Function.LeftInverse dec enc) (H : ∀ h b, b ∈ T.moves h → b ∈ range enc) :
    Map0 (reduceArena T enc H) T where
  symbol := enc
  strat _ s h := T.repair h (enc (s (h.map dec)))
  sc _ n s t h g hg := congrArg (fun a => T.repair g (enc a)) (h (g.map dec) (by simpa using hg))
  pm y hy i := by rw [hist_map]; exact hy i
  sm _ _ _ h := T.repair_mem h _
  liftRun p s hs x hx hf := by
    have ex (i : ℕ) : enc (dec (x i)) = x i := by obtain ⟨a, ha⟩ := H _ _ (hx i); rw [← ha, he]
    have hist (i : ℕ) : ((history x i).map dec).map enc = history x i := by
      rw [← hist_map, ← hist_map]; exact congrArg (history · i) (funext ex)
    refine ⟨dec ∘ x, fun i => ?_, fun i hi => ?_, funext ex⟩
    · change enc (dec (x i)) ∈ T.moves ((history (dec ∘ x) i).map enc)
      rw [ex, hist_map, hist]; exact hx i
    · have hm := hs ((history x i).map dec)
      change enc (s ((history x i).map dec)) ∈ T.moves _ at hm
      rw [hist] at hm
      have h := hf i hi
      change x i = T.repair _ _ at h
      rw [T.repair_eq hm] at h
      rw [hist_map]; exact (congrArg dec h).trans (he _)

/-- Use a small alphabet for the marked game and re - encode its moves in a single ZFC set. -/
private theorem root_refines : RootRefinement.{u} := by
  classical
  intro T hT U ho
  obtain ⟨M, hM⟩ := hT
  let A := Shrink.{u} M
  let e : A ≃ M := (equivShrink M).symm
  let enc (a : A) := (e a).val
  have enci : Function.Injective enc := Subtype.val_injective.comp e.injective
  have hm : Nonempty M := ⟨⟨(T.pruned []).choose, hM [] _ (T.pruned []).choose_spec⟩⟩
  have ha : Nonempty A := hm.map e.symm
  let aTopo : TopologicalSpace A := ⊥
  have aDiscrete : DiscreteTopology A := ⟨rfl⟩
  have bound (h : List ZFSet) (b : ZFSet) (hb : b ∈ T.moves h) : b ∈ range enc :=
    ⟨e.symm ⟨b, hM h b hb⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
  let B := reduceArena T enc bound
  let f := reduceMap T enc (Function.invFun enc) (Function.leftInverse_invFun enci) bound
  let V := f.base ⁻¹' U
  have op : IsOpen V := ho.preimage f.cont
  let D := rootTargets B V
  let hnil := rootTargets_nil B V
  let g := markedMap B D hnil
  obtain ⟨N, ⟨b⟩⟩ := exists_alphabet (Mark A)
  let c (t : Mark A) := (b t).val
  have ci : Function.Injective c := Subtype.val_injective.comp b.injective
  have hmA : Nonempty (Mark A) := ⟨blank ha.some⟩
  let d := Function.invFun c
  let S := expandArena (markedArena B D hnil) c d
  let m := expandMap (markedArena B D hnil) c d (Function.leftInverse_invFun ci)
  let k := (m.trans (g.trans f)).zero
  refine ⟨⟨S, ⟨N, fun h a ⟨z, _, hz⟩ => hz ▸ (b z).prop⟩, k, ?_⟩⟩
  have eq : k.base ⁻¹' U = (fun y : S.body => y.val 1) ⁻¹' {a | flagged (d a)} := by
    ext y
    exact payoff_flagged op (m.pm y y.prop)
  rw [eq]
  exact (isClopen_discrete _).preimage ((continuous_apply 1).comp continuous_subtype_val)

/-- **Martin's Borel determinacy theorem.** For every non-empty set of moves `A`, every Borel
payoff set `S ⊆ A^ℕ` (for the product of the discrete topologies) is determined
(D. A. Martin, *Borel determinacy*, Ann. of Math. 102 (1975) 363–371; Moschovakis,
*Descriptive Set Theory*, 2nd ed., AMS 2009, Theorem 6F.1, which also allows games with rules).
The Borel sets here are those of the σ-algebra generated by the open sets, as in Moschovakis §6A;
`A` may be uncountable. -/
public theorem determined_of_measurableSet_borel {A : Type*} [Nonempty A] [TopologicalSpace A]
    [DiscreteTopology A] {S : Set (ℕ → A)} (hS : MeasurableSet[borel (ℕ → A)] S) :
    Determined S :=
  determined_of_rootRefinement root_refines hS

end MathlibExt.SetTheory.DeterminacyWanted
