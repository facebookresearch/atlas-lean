/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.OptimalBlocksWorldPlanningDefs
import MathlibExt.Computability.TuringMachine.Composition
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GeodeticSetMemNP
import CSLibExt.Computability.Complexity.Karp.ManipulationInstanceCheck
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Chain
import Mathlib.Tactic.Linarith

/-!
# OPTIMAL BLOCKS-WORLD PLANNING belongs to NP

Moving the blocks to the table and rebuilding gives a linear bound on the shortest plan.
A certificate records the successive states and ranks for the two endpoint configurations.
-/

namespace MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Computability
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open MetaMathlibExt.Complexity.NPComplete.GeodeticSet
open Cslib.Complexity.Karp.ManipulationInstance (bitDecode_prod_eq)

private inductive Route {n : ℕ} : State n → State n → ℕ → Prop
  | nil (s) : Route s s 0
  | cons {s u t k} : Move s u → Route u t k → Route s t (k + 1)

private theorem Route.append {n k j} {s u t : State n} (p : Route s u k) (q : Route u t j) :
    Route s t (k + j) := by
  induction p with
  | nil => simpa using q
  | cons h _ ih => simpa [Nat.succ_add] using Route.cons h (ih q)

private theorem route_of_chain {n} (s : State n) (ps : List (State n))
    (h : (s :: ps).IsChain Move) : Route s ((s :: ps).getLast (by simp)) ps.length := by
  induction ps generalizing s with
  | nil => exact .nil _
  | cons u ps ih =>
    obtain ⟨e, h⟩ := List.isChain_cons_cons.mp h
    exact .cons e (ih u h)

private theorem Route.chain {n k} {s t : State n} (p : Route s t k) :
    ∃ ps : List (State n), ps.length = k ∧ (s :: ps).IsChain Move ∧
      (s :: ps).getLast (by simp) = t := by
  induction p with
  | nil => exact ⟨[], rfl, .singleton _, rfl⟩
  | cons h _ ih =>
    obtain ⟨ps, rfl, hc, he⟩ := ih
    exact ⟨_ :: ps, rfl, List.isChain_cons_cons.mpr ⟨h, hc⟩, he⟩

private theorem feasible_iff (i : OptimalBlocksWorldPlanningInstance) :
    OptimalBlocksWorldPlanningFeasible i ↔ ∃ k ≤ i.2.2,
      Route (decodeState i.1.length i.1) (decodeState i.1.length i.2.1) k := by
  constructor
  · rintro ⟨ps, hk, hc, he⟩
    exact ⟨_, hk, he ▸ route_of_chain _ ps hc⟩
  · rintro ⟨k, hk, hp⟩
    obtain ⟨ps, hl, hc, he⟩ := hp.chain
    exact ⟨ps, hl ▸ hk, hc, he⟩

private def Ranked {n} (s : State n) (r : Fin n → ℕ) : Prop :=
  ∀ a b, s a = some b → r b < r a

private def UniqueSupport {n} (s : State n) : Prop :=
  ∀ a b d, s a = some d → s b = some d → a = b

private theorem rank_exists {n} {s : State n}
    (h : ∀ b, ¬ Relation.TransGen (fun x y => s x = some y) b b) :
    ∃ r, Ranked s r ∧ ∀ a, r a ≤ n := by
  classical
  let below (a : Fin n) := Finset.univ.filter (Relation.TransGen (fun x y => s x = some y) a)
  refine ⟨fun a => (below a).card, fun a b hab => Finset.card_lt_card ?_, fun a => ?_⟩
  · apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨fun x hx => ?_, fun e => h b ?_⟩
    · simp only [below, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.head hab
    · have hb : b ∈ below a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, .single hab⟩
      rw [← e] at hb
      exact (Finset.mem_filter.mp hb).2
  · exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)

private theorem Ranked.acyclic {n} {s : State n} {r} (h : Ranked s r) (a : Fin n) :
    ¬ Relation.TransGen (fun x y => s x = some y) a a := by
  intro hc
  have decrease {b c} (p : Relation.TransGen (fun x y => s x = some y) b c) : r c < r b := by
    induction p with
    | single e => exact h _ _ e
    | tail _ e ih => exact (h _ _ e).trans ih
  exact (lt_irrefl _) (decrease hc)

private def raised {n} (s : State n) : Finset (Fin n) :=
  Finset.univ.filter fun a => s a ≠ none

private theorem flatten_routes {n} (s : State n) (hu : UniqueSupport s)
    (r : Fin n → ℕ) (hr : Ranked s r) :
    ∃ k ≤ (raised s).card, Route s (fun _ => none) k ∧ Route (fun _ => none) s k := by
  classical
  by_cases hn : (raised s).Nonempty
  · obtain ⟨a, ha, hmax⟩ := (raised s).exists_max_image r hn
    have mem (b : Fin n) : b ∈ raised s ↔ s b ≠ none := by simp [raised]
    obtain ⟨b, hab⟩ := Option.ne_none_iff_exists'.mp (mem a |>.mp ha)
    have clear : Clear s a := by
      intro x hx
      exact (hmax x ((mem x).mpr (by simp [hx]))).not_gt (hr x a hx)
    let t := Function.update s a none
    have ht (x) : t x = if x = a then none else s x := by simp [t, Function.update_apply]
    have old {x d} (e : t x = some d) : s x = some d := by
      by_cases h : x = a
      · simp [ht, h] at e
      · simpa [ht, h] using e
    have hut : UniqueSupport t := fun x y d hx hy => hu x y d (old hx) (old hy)
    have hrt : Ranked t r := fun x y h => hr x y (old h)
    have hset : raised t = (raised s).erase a := by
      ext x
      by_cases h : x = a <;> simp [raised, ht, h]
    have smaller : (raised t).card < (raised s).card := by
      rw [hset]
      exact Finset.card_lt_card (Finset.erase_ssubset ha)
    have down : Move s t := ⟨a, clear, Or.inl ⟨(mem a).mp ha, rfl⟩⟩
    have up : Move t s := by
      refine ⟨a, fun x hx => clear x (old hx), Or.inr ⟨b, ?_, ?_, ?_⟩⟩
      · exact fun e => clear a (e ▸ hab)
      · intro x hx
        have e := hu x a b (old hx) hab
        simp [ht, e] at hx
      · funext x
        by_cases h : x = a <;> simp [ht, h, hab]
    obtain ⟨k, hk, f, g⟩ := flatten_routes t hut r hrt
    exact ⟨k + 1, by omega, .cons down f, g.append (.cons up (.nil _))⟩
  · have hs : s = fun _ => none := by
      funext x
      by_contra h
      exact hn ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [hs]
    exact ⟨0, Nat.zero_le _, .nil _, .nil _⟩
termination_by (raised s).card

private theorem short_route {i : OptimalBlocksWorldPlanningInstance}
    (hw : WellFormed i) (hy : OptimalBlocksWorldPlanningFeasible i) :
    ∃ k, k ≤ i.2.2 ∧ k ≤ 2 * i.1.length ∧
      Route (decodeState i.1.length i.1) (decodeState i.1.length i.2.1) k := by
  obtain ⟨k, hk, p⟩ := (feasible_iff i).mp hy
  by_cases small : k ≤ 2 * i.1.length
  · exact ⟨k, hk, small, p⟩
  obtain ⟨ri, hri, _⟩ := rank_exists hw.1.2.2.2
  obtain ⟨rg, hrg, _⟩ := rank_exists hw.2.1.2.2.2
  obtain ⟨u, hu, down, _⟩ := flatten_routes _ hw.1.2.2.1 ri hri
  obtain ⟨v, hv, _, up⟩ := flatten_routes _ hw.2.1.2.2.1 rg hrg
  have bound (s : State i.1.length) : (raised s).card ≤ i.1.length :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have := hu.trans (bound _)
  have := hv.trans (bound _)
  exact ⟨u + v, by omega, by omega, down.append up⟩

private def value {n} : Option (Fin n) → ℕ
  | none => 0
  | some d => d.val + 1

private theorem value_inj {n} : Function.Injective (@value n) := by
  rintro (_ | a) (_ | b) h <;> simp_all [value, Fin.ext_iff]

private def row {n} (s : State n) := List.ofFn fun b => value (s b)

private def Fits {n} (l : List ℕ) (s : State n) : Prop :=
  ∀ b : Fin n, l.getD b 0 = value (s b)

private theorem row_fits {n} (s : State n) : Fits (row s) s := by
  intro b
  simp [row, List.getD_eq_getElem?_getD]

private theorem row_le {n} (s : State n) (a : ℕ) (ha : a ∈ row s) : a ≤ n := by
  obtain ⟨b, rfl⟩ := List.mem_ofFn.mp ha
  cases h : s b with
  | none => exact Nat.zero_le _
  | some d => exact d.isLt

private theorem decode_fits {n} {l : List ℕ} (h : ∀ a ∈ l, a ≤ n) :
    Fits l (decodeState n l) := by
  intro b
  have hb : l.getD b 0 ≤ n := by
    by_cases hl : b.val < l.length
    · rw [List.getD_eq_getElem _ _ hl]
      exact h _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]
      exact Nat.zero_le _
  unfold decodeState
  cases e : l.getD b 0 with
  | zero => rfl
  | succ d => simp [show d < n by omega, value]

private def Covers (J : List ℕ) (m : ℕ) : Prop :=
  0 ∈ J ∧ ∀ b ∈ J, b < m → b + 1 ∈ J

private theorem Covers.mem {J m} (h : Covers J m) {b} (hb : b ≤ m) : b ∈ J := by
  induction b with
  | zero => exact h.1
  | succ b ih => exact h.2 b (ih (by omega)) (by omega)

private def Every (J : List ℕ) (m : ℕ) (P : ℕ → Prop) : Prop := ∀ b ∈ J, b < m → P b

private def SomeIndex (J : List ℕ) (m : ℕ) (P : ℕ → Prop) : Prop := ∃ b ∈ J, b < m ∧ P b

private theorem every_iff {J m} (hc : Covers J m) (P : ℕ → Prop) :
    Every J m P ↔ ∀ b : Fin m, P b := by
  exact ⟨fun h b => h _ (hc.mem b.isLt.le) b.isLt, fun h b _ hb => h ⟨b, hb⟩⟩

private theorem some_iff {J m} (hc : Covers J m) (P : ℕ → Prop) :
    SomeIndex J m P ↔ ∃ b : Fin m, P b := by
  constructor
  · rintro ⟨b, _, hb, hp⟩
    exact ⟨⟨b, hb⟩, hp⟩
  · rintro ⟨b, hp⟩
    exact ⟨b, hc.mem b.isLt.le, b.isLt, hp⟩

private def ConfigurationCheck (J : List ℕ) (n : ℕ) (l ranks : List ℕ) : Prop :=
  l.length = n ∧ (∀ v ∈ l, v ≤ n) ∧
    Every J n fun a => Every J n fun b =>
      (l.getD a 0 = l.getD b 0 → l.getD a 0 ≠ 0 → a = b) ∧
      (l.getD a 0 = b + 1 → ranks.getD b 0 < ranks.getD a 0)

private theorem same_nonzero_iff {n} (s : State n) :
    (∀ a b : Fin n, value (s a) = value (s b) → value (s a) ≠ 0 → a.val = b.val) ↔
      UniqueSupport s := by
  constructor
  · intro h a b d ha hb
    exact Fin.ext (h a b (by simp [ha, hb]) (by simp [ha, value]))
  · intro h a b he hn
    cases ha : s a with
    | none => simp [ha, value] at hn
    | some d => exact congrArg Fin.val (h a b d ha ((value_inj he).symm.trans ha))

private theorem configuration_spec {J n l ranks} (hc : Covers J n) :
    ConfigurationCheck J n l ranks ↔ l.length = n ∧ (∀ v ∈ l, v ≤ n) ∧
      UniqueSupport (decodeState n l) ∧ Ranked (decodeState n l) (fun b => ranks.getD b 0) := by
  unfold ConfigurationCheck
  refine and_congr_right fun _ => and_congr_right fun hl => ?_
  simp only [every_iff hc, forall_and]
  rw [← same_nonzero_iff]
  have hval := decode_fits hl
  have hs (a b : Fin n) : l.getD a 0 = b.val + 1 ↔ decodeState n l a = some b := by
    rw [hval a]
    exact ⟨fun e => value_inj (show value _ = value (some b) from e),
      fun e => by rw [e]; rfl⟩
  unfold Fits at hval
  simp only [hs, Ranked]
  simp only [hval]

private def MoveCheck (J : List ℕ) (n : ℕ) (l u : List ℕ) : Prop :=
  SomeIndex J n fun b =>
    Every J n (fun a => l.getD a 0 ≠ b + 1) ∧
    ((l.getD b 0 ≠ 0 ∧ u.getD b 0 = 0) ∨
      SomeIndex J n (fun d => d ≠ b ∧ Every J n (fun a => l.getD a 0 ≠ d + 1) ∧
        u.getD b 0 = d + 1)) ∧
    Every J n (fun a => a ≠ b → u.getD a 0 = l.getD a 0)

private theorem move_spec {J n l u} {s t : State n} (hc : Covers J n)
    (hl : Fits l s) (hu : Fits u t) : MoveCheck J n l u ↔ Move s t := by
  have atBlock (v : Option (Fin n)) (b : Fin n) : value v = b.val + 1 ↔ v = some b :=
    ⟨fun h => value_inj (show value v = value (some b) from h), fun h => by rw [h]; rfl⟩
  have atTable (v : Option (Fin n)) : value v = 0 ↔ v = none :=
    ⟨fun h => value_inj (show value v = value (none : Option (Fin n)) from h),
      fun h => by rw [h]; rfl⟩
  have upd (b : Fin n) (v : Option (Fin n)) :
      t = Function.update s b v ↔ t b = v ∧ ∀ a ≠ b, t a = s a := by
    constructor
    · rintro rfl
      exact ⟨Function.update_self .., fun a h => Function.update_of_ne h ..⟩
    · rintro ⟨atB, rest⟩
      funext a
      by_cases h : a = b <;> simp [h, atB, rest]
  unfold Fits at hl hu
  simp only [MoveCheck, some_iff hc, every_iff hc, Move, Clear, upd]
  simp only [ne_eq, hl, hu, atBlock, atTable, value_inj.eq_iff, Fin.val_inj]
  constructor
  · rintro ⟨b, clear, (⟨old, dest⟩ | ⟨d, ne, cd, dest⟩), rest⟩
    · exact ⟨b, clear, Or.inl ⟨old, dest, rest⟩⟩
    · exact ⟨b, clear, Or.inr ⟨d, ne, cd, dest, rest⟩⟩
  · rintro ⟨b, clear, ⟨old, dest, rest⟩ | ⟨d, ne, cd, dest, rest⟩⟩
    · exact ⟨b, clear, Or.inl ⟨old, dest⟩, rest⟩
    · exact ⟨b, clear, Or.inr ⟨d, ne, cd, dest⟩, rest⟩

private theorem Route.states {n k} {s t : State n} (p : Route s t k) :
    ∃ f : ℕ → State n, f 0 = s ∧ f k = t ∧ ∀ j < k, Move (f j) (f (j + 1)) := by
  induction p with
  | nil s => exact ⟨fun _ => s, rfl, rfl, by simp⟩
  | @cons s u t k e _ ih =>
    obtain ⟨f, hf, ht, hm⟩ := ih
    refine ⟨Nat.rec s (fun j _ => f j), rfl, ht, ?_⟩
    rintro (_ | j) hj
    · simpa only [Nat.rec_zero, Nat.rec_add_one, hf] using e
    · exact hm j (by omega)

private theorem route_of_states {n k} (f : ℕ → State n)
    (h : ∀ j < k, Move (f j) (f (j + 1))) : Route (f 0) (f k) k := by
  induction k generalizing f with
  | zero => exact .nil _
  | succ k ih =>
    exact .cons (h 0 (by omega)) (ih (fun j => f (j + 1)) (fun j hj => h (j + 1) (by omega)))

private abbrev Cert := List ℕ × ℕ × ℕ × List ℕ × List ℕ × List (List ℕ)

private def PlanCheck (J : List ℕ) (n k : ℕ) (initial goal : List ℕ)
    (rows : List (List ℕ)) : Prop :=
  (∀ l ∈ rows, ∀ a ∈ l, a ≤ n) ∧
  Every J n (fun b => (rows.getD 0 []).getD b 0 = initial.getD b 0 ∧
    (rows.getD k []).getD b 0 = goal.getD b 0) ∧
  Every J k (fun j => MoveCheck J n (rows.getD j []) (rows.getD (j + 1) []))

private def Accept (i : OptimalBlocksWorldPlanningInstance) (c : Cert) : Prop :=
  let (J, n, k, ri, rg, rows) := c
  Covers J n ∧ Covers J k ∧ ConfigurationCheck J n i.1 ri ∧
    ConfigurationCheck J n i.2.1 rg ∧ 0 < i.2.2 ∧ k ≤ i.2.2 ∧ PlanCheck J n k i.1 i.2.1 rows

private theorem accept_sound {i c} (h : Accept i c) :
    WellFormed i ∧ OptimalBlocksWorldPlanningFeasible i := by
  obtain ⟨J, n, k, ri, rg, rows⟩ := c
  obtain ⟨hn, hk, ci, cg, hpos, hle, hb, he, hm⟩ := h
  obtain ⟨rfl, li, ui, rki⟩ := (configuration_spec hn).mp ci
  obtain ⟨lg, bg, ug, rkg⟩ := (configuration_spec hn).mp cg
  refine ⟨⟨⟨rfl, li, ui, rki.acyclic⟩, ⟨lg, bg, ug, rkg.acyclic⟩, hpos⟩,
    (feasible_iff i).mpr ⟨k, hle, ?_⟩⟩
  let f j := decodeState i.1.length (rows.getD j [])
  have fit (j : ℕ) : Fits (rows.getD j []) (f j) := by
    apply decode_fits
    by_cases hj : j < rows.length
    · rw [List.getD_eq_getElem _ _ hj]
      exact hb _ (List.getElem_mem _)
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  have ends := (every_iff hn _).mp he
  have hf : f 0 = decodeState i.1.length i.1 := by
    funext b
    exact value_inj (((fit 0 b).symm.trans (ends b).1).trans (decode_fits li b))
  have hg : f k = decodeState i.1.length i.2.1 := by
    funext b
    exact value_inj (((fit k b).symm.trans (ends b).2).trans (decode_fits bg b))
  rw [← hf, ← hg]
  exact route_of_states f fun j hj =>
    (move_spec hn (fit j) (fit _)).mp ((every_iff hk _).mp hm ⟨j, hj⟩)

private theorem length_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : (bitEncode (a, b)).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp

private theorem length_rows (m : ℕ) (rs : List (List ℕ))
    (h : ∀ l ∈ rs, l.length ≤ m ∧ ∀ a ∈ l, a < m) :
    (bitEncode rs).length ≤ rs.length * (2 * (m * (2 * m + 1)) + 1) := by
  induction rs with
  | nil => exact Nat.zero_le _
  | cons l rs ih =>
    obtain ⟨hl, hv⟩ := h l List.mem_cons_self
    have hh := bounded_nat_list_encode_length_le l m hl hv
    have ht := ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))
    change (delimit (bitEncode l) ++ bitEncode rs).length ≤ _
    rw [List.length_append, length_delimit, List.length_cons, Nat.succ_mul rs.length]
    omega

private theorem accept_complete {i : OptimalBlocksWorldPlanningInstance}
    (hw : WellFormed i) (hy : OptimalBlocksWorldPlanningFeasible i) :
    ∃ c, Accept i c ∧ (bitEncode c).length ≤ 20 * (2 * i.1.length + 3) ^ 3 := by
  let n := i.1.length
  obtain ⟨k, hkl, hkn, p⟩ := short_route hw hy
  obtain ⟨f, hi, hg, hm⟩ := p.states
  obtain ⟨ri, hri, bri⟩ := rank_exists hw.1.2.2.2
  obtain ⟨rg, hrg, brg⟩ := rank_exists hw.2.1.2.2.2
  let m := 2 * n + 2
  let J := List.range (2 * n + 1)
  let rows := List.ofFn fun j : Fin (k + 1) => row (f j)
  have cover (z : ℕ) (hz : z ≤ 2 * n) : Covers J z := by
    refine ⟨List.mem_range.mpr (by omega), fun j _ hj => List.mem_range.mpr (by omega)⟩
  have hn := cover n (by omega)
  have hk := cover k hkn
  have getRow (j : ℕ) (hj : j ≤ k) : rows.getD j [] = row (f j) := by
    have lt : j < rows.length := by simp only [rows, List.length_ofFn]; omega
    rw [List.getD_eq_getElem _ _ lt]
    simp only [rows, List.getElem_ofFn]
  have getRank (r : Fin n → ℕ) (b : Fin n) : (List.ofFn r).getD b 0 = r b := by
    simp [List.getD_eq_getElem?_getD]
  refine ⟨(J, n, k, List.ofFn ri, List.ofFn rg, rows), ?_, ?_⟩
  · refine ⟨hn, hk, (configuration_spec hn).mpr ⟨rfl, hw.1.2.1, hw.1.2.2.1, ?_⟩,
      (configuration_spec hn).mpr ⟨hw.2.1.1, hw.2.1.2.1, hw.2.1.2.2.1, ?_⟩,
      hw.2.2, hkl, ?_, (every_iff hn _).mpr ?_, (every_iff hk _).mpr ?_⟩
    · simpa only [getRank] using hri
    · simpa only [getRank] using hrg
    · intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      exact row_le _
    · intro b
      simp only [getRow 0 (Nat.zero_le _), getRow k le_rfl, row_fits _ b, hi, hg]
      exact ⟨(decode_fits hw.1.2.1 b).symm, (decode_fits hw.2.1.2.1 b).symm⟩
    · intro j
      rw [getRow _ j.isLt.le, getRow _ j.isLt]
      exact (move_spec hn (row_fits _) (row_fits _)).mpr (hm _ j.isLt)
  · have jLen := bounded_nat_list_encode_length_le J m (by simp [J, m])
        (fun a ha => (List.mem_range.mp ha).trans_le (by dsimp [m]; omega))
    have rankLen (r : Fin n → ℕ) (hr : ∀ b, r b ≤ n) :
        (bitEncode (List.ofFn r)).length ≤ m * (2 * m + 1) := by
      apply bounded_nat_list_encode_length_le _ _ (by simp [m]; omega)
      intro a ha
      obtain ⟨b, rfl⟩ := List.mem_ofFn.mp ha
      have := hr b
      dsimp [m]
      omega
    have rowsLen := length_rows m rows (by
      intro l hl
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hl
      refine ⟨by simp [row, m, n]; omega, fun a ha => ?_⟩
      have := row_le (f j) a ha
      dsimp [m, n]
      omega)
    have numLen (a : ℕ) (ha : a < m) : (bitEncode a).length ≤ m := by
      rw [BinaryNatEncoding.length_bitEncode]
      exact Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
    have hnLen := numLen n (by dsimp [m]; omega)
    have hkLen := numLen k (by dsimp [m, n]; omega)
    have hrLen := rankLen ri bri
    have hgLen := rankLen rg brg
    have lr : rows.length ≤ m := by simp [rows, m, n]; omega
    have bound := rowsLen.trans (Nat.mul_le_mul_right _ lr)
    simp only [length_pair]
    change _ ≤ 20 * (2 * n + 3) ^ 3
    have total : 2 * (m * (2 * m + 1)) * 3 + 4 * m + 5 +
        m * (2 * (m * (2 * m + 1)) + 1) ≤ 20 * (2 * n + 3) ^ 3 := by
      dsimp [m]
      ring_nf
      omega
    omega

/-! ### Polynomial-time checks on decoded data

The checks use `Reads` and `Tests` of `CSLibExt.Complexity.NPComplete.GeodeticSetMemNP`. -/

section

variable {X A : Type} [BitstringEncoding X] [BitstringEncoding A]

private theorem reads_succ {f : X → ℕ} (hf : Reads f) : Reads fun x => f x + 1 := by
  obtain ⟨F, hp, hr⟩ := hf
  refine ⟨_, polyEncodeAdd hp (KeyTheorems.PHCollapse.polyConst (encodeNat 1)), ?_⟩
  intro s x h
  have e : decodeNat (F s) = f x := Option.some.inj (hr h)
  change some (decodeNat (encodeNat _)) = _
  simp [e]

private theorem reads_get {l : X → List A} {j : X → ℕ} (hl : Reads l) (hj : Reads j) (a : A) :
    Reads fun x => (l x).getD (j x) a := by
  obtain ⟨L, hp, hL⟩ := hl
  obtain ⟨N, hq, hN⟩ := hj
  refine ⟨_, polyIte (polyFrameLt hq hp) (polyFrameAt hq hp)
    (KeyTheorems.PHCollapse.polyConst (bitEncode a)), ?_⟩
  intro s x h
  have e : decodeNat (N s) = j x := Option.some.inj (hN h)
  by_cases hj : j x < (l x).length
  · have hi : decodeNat (N s) < (l x).length := e ▸ hj
    simpa [frameLt_decode (hL h), e, hj, List.getD_eq_getElem _ _ hj] using
      frameAt_decode (hL h) hi
  · simp [frameLt_decode (hL h), e, hj]

private theorem tests_le {a b : X → ℕ} (ha : Reads a) (hb : Reads b) :
    Tests fun x => a x ≤ b x := by simpa using (Tests.lt hb ha).not

private theorem tests_length_eq {l : X → List A} {v : X → ℕ} (hl : Reads l) (hv : Reads v) :
    Tests fun x => (l x).length = v x := by
  obtain ⟨L, hl, el⟩ := hl
  obtain ⟨V, hv, ev⟩ := hv
  refine ⟨_, polyFrameCountEq hv hl, fun s x hx => ?_⟩
  have h : decodeNat (V s) = v x := Option.some.inj (ev hx)
  simp [frameCountEq_decode (el hx), h]

end

-- The nested checks compose lookups under several bounded quantifiers.
private theorem check_accept : Tests (fun q : OptimalBlocksWorldPlanningInstance × Cert =>
    Accept q.1 q.2) := by
  dsimp only [Accept, PlanCheck, ConfigurationCheck, MoveCheck, Covers, Every, SomeIndex]
  repeat' first
    | exact Reads.input
    | exact Reads.const _
    | apply Reads.fst
    | apply Reads.snd
    | apply reads_succ
    | apply reads_get
    | apply Tests.and
    | apply Tests.or
    | apply Tests.not
    | apply Tests.all
    | apply Tests.any
    | apply Tests.imp
    | apply tests_length_eq
    | apply Tests.eq
    | apply Tests.mem
    | apply Tests.lt
    | apply tests_le

private theorem verifier : ∃ V : Bits × Bits → Bool, IsPolyTime V ∧
    ∀ x w, V (x, w) = true ↔ ∃ i c, bitDecode x = some i ∧ bitDecode w = some c ∧ Accept i c := by
  obtain ⟨test, ht, he⟩ := check_accept
  let V (q : Bits × Bits) :=
    (bitDecode (α := OptimalBlocksWorldPlanningInstance) q.1).isSome &&
    (bitDecode (α := Cert) q.2).isSome && test (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
    have hx := polyFirstFrame.comp hu
    have hw := polyAfterFrame.comp hu
    have hl := polyDecodable_list polyDecodable_nat
    have hi := polyDecodable_prod hl (polyDecodable_prod hl polyDecodable_nat)
    have hc := polyDecodable_prod hl (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat (polyDecodable_prod hl
        (polyDecodable_prod hl (polyDecodable_list hl)))))
    apply KeyTheorems.PHCollapse.polyFromRaw (IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hi _ hx) (hc _ hw)) ((polyPack hx hw).comp ht))
    rintro ⟨x, w⟩
    have pair : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [V, pair, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      StreamScan.unframeBits_encode]
  · intro x w
    cases hx : bitDecode (α := OptimalBlocksWorldPlanningInstance) x with
    | none => simp [V, hx]
    | some i =>
      cases hw : bitDecode (α := Cert) w with
      | none => simp [V, hw]
      | some c =>
        have hp : bitDecode (α := OptimalBlocksWorldPlanningInstance × Cert) (delimit x ++ w) =
            some (i, c) := by
          rw [bitDecode_prod_eq, undelimit_delimit]
          simp only [Option.bind_some, hx, hw, Option.map_some]
        simp [V, hx, hw, he hp]

/-- **OPTIMAL BLOCKS-WORLD PLANNING belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem optimalBlocksWorldPlanning_mem_NP :
    optimalBlocksWorldPlanningDec ∈ Cslib.Complexity.NP := by
  classical
  obtain ⟨V, hp, hv⟩ := verifier
  refine ⟨20 * (2 * Polynomial.X + 3) ^ 3, V, hp, fun x => ?_⟩
  cases hx : bitDecode (α := OptimalBlocksWorldPlanningInstance) x with
  | none => simp [optimalBlocksWorldPlanningDec, hx, hv]
  | some i =>
    simp only [optimalBlocksWorldPlanningDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hy⟩
      obtain ⟨c, h, bound⟩ := accept_complete hw hy
      have hn := decoded_fst_list_length_le hx
      refine ⟨bitEncode c, ?_, (hv _ _).mpr ⟨i, c, hx, bitDecode_bitEncode c, h⟩⟩
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      exact bound.trans (by gcongr)
    · rintro ⟨w, _, hw⟩
      obtain ⟨j, c, hj, _, hc⟩ := (hv _ _).mp hw
      rw [hx] at hj
      exact Option.some.inj hj ▸ accept_sound hc

end MetaMathlibExt.Complexity.NPComplete.OptimalBlocksWorldPlanning
