/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTimeDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.HamPathComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Perm.Basic
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME

* `satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMeanFlowTime`: SAT has a polynomial-time
  many-one reduction to TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime

/-! ### Orders of jobs -/

/-- A job: the lengths of its tasks on the first and on the second processor. -/
private abbrev Job := ℕ × ℕ

private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private def load : List Job → ℕ
  | [] => 0
  | x :: l => x.1 * (l.length + 1) + load l

private def cost : ℕ → List Job → ℕ
  | _, [] => 0
  | b, x :: l => max b x.1 * (l.length + 1) + cost x.2 l

private def Trail : ℕ → List Job → ℕ → Prop
  | u, [], v => u = v
  | u, x :: l, v => x.1 = u ∧ Trail x.2 l v

private def Rising : ℕ → List Job → Prop
  | _, [] => True
  | b, x :: l => b ≤ x.1 ∧ Rising x.2 l

private def hubs (h : ℕ) (l : List Job) : ℕ := l.countP (fun x => x.1 = h)
private def light (h : ℕ) (l : List Job) : ℕ := l.countP (fun x => x.1 ≠ h)
private def mass (h : ℕ) (l : List Job) : ℕ := (l.map fun x => if x.1 = h then 0 else x.1).sum

private def after (h : ℕ) : List Job → ℕ
  | [] => 0
  | x :: l => (if x.1 = h then light h l else 0) + after h l

private theorem hubs_cons (h : ℕ) (x : Job) (l : List Job) :
    hubs h (x :: l) = hubs h l + if x.1 = h then 1 else 0 := by
  simp [hubs, List.countP_cons]

private theorem light_cons (h : ℕ) (x : Job) (l : List Job) :
    light h (x :: l) = light h l + if x.1 = h then 0 else 1 := by
  by_cases hx : x.1 = h <;> simp [light, hx]

private theorem mass_cons (h : ℕ) (x : Job) (l : List Job) :
    mass h (x :: l) = (if x.1 = h then 0 else x.1) + mass h l := by
  simp [mass]

private theorem hubs_add_light (h : ℕ) (l : List Job) : hubs h l + light h l = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [hubs_cons, light_cons, List.length_cons]; split <;> omega

private theorem mass_le {h V : ℕ} {l : List Job} (hV : ∀ x ∈ l, x.1 ≠ h → x.1 ≤ V) :
    mass h l ≤ V * light h l := by
  induction l with
  | nil => simp [mass]
  | cons x l ih =>
    have := ih fun y hy => hV y (List.mem_cons_of_mem _ hy)
    have hx := hV x List.mem_cons_self
    rw [mass_cons, light_cons]
    split
    · simpa using this
    · rename_i hne
      have := hx hne
      rw [Nat.mul_add, Nat.mul_one]
      omega

private theorem load_lower {h V : ℕ} {l : List Job} (hV : ∀ x ∈ l, x.1 ≠ h → x.1 ≤ V) :
    h * tri (hubs h l) + hubs h l * mass h l + h * after h l ≤ load l + V * after h l := by
  induction l with
  | nil => simp [hubs, mass, tri, after]
  | cons x l ih =>
    have ih := ih fun y hy => hV y (List.mem_cons_of_mem _ hy)
    have hm := mass_le (l := l) fun y hy => hV y (List.mem_cons_of_mem _ hy)
    have hl := hubs_add_light h l
    rw [hubs_cons, mass_cons, after, load, ← hl]
    by_cases hx : x.1 = h
    · simp only [hx, ite_true, tri]
      nlinarith
    · simp only [hx, ite_false, Nat.add_zero, Nat.zero_add]
      nlinarith [Nat.zero_le (x.1 * light h l)]

private theorem load_upper (h : ℕ) (l : List Job) :
    load l ≤ h * (tri (hubs h l) + after h l) + l.length * mass h l := by
  induction l with
  | nil => simp [load]
  | cons x l ih =>
    have hl := hubs_add_light h l
    rw [← hl] at ih
    rw [hubs_cons, mass_cons, after, load, List.length_cons, ← hl]
    by_cases hx : x.1 = h
    · simp only [hx, ite_true, tri]
      nlinarith
    · simp only [hx, ite_false, Nat.add_zero, Nat.zero_add]
      nlinarith

private theorem load_le_cost (b : ℕ) (l : List Job) : load l ≤ cost b l := by
  induction l generalizing b with
  | nil => simp [load]
  | cons x l ih =>
    have := ih x.2
    have := Nat.mul_le_mul_right (l.length + 1) (le_max_right b x.1)
    rw [load, cost]
    omega

private theorem hubs_le_length (h : ℕ) (l : List Job) : hubs h l ≤ l.length := List.countP_le_length

private theorem rising_or {h b : ℕ} {l : List Job} (hb : b ≤ h) (hl : ∀ x ∈ l, x.2 ≤ h) :
    Rising b l ∨ (0 < light h l ∧ load l + hubs h l ≤ cost b l + after h l) := by
  induction l generalizing b with
  | nil => exact .inl trivial
  | cons x l ih =>
    have hle := load_le_cost x.2 l
    have hlen := hubs_le_length h l
    rw [light_cons, hubs_cons, after, load, cost]
    by_cases hx : b ≤ x.1
    · rw [max_eq_right hx]
      rcases ih (hl x List.mem_cons_self) fun y hy => hl y (List.mem_cons_of_mem _ hy) with h' | h'
      · exact .inl ⟨hx, h'⟩
      · right
        split <;> omega
    · right
      have hne : x.1 ≠ h := by omega
      have := Nat.mul_le_mul_right (l.length + 1) (show x.1 + 1 ≤ max b x.1 by omega)
      rw [Nat.add_mul, one_mul] at this
      simp only [hne, ite_false]
      omega

private theorem rising_sum {u v : ℕ} {l : List Job} (h : Rising u l) (huv : u ≤ v)
    (hl : ∀ x ∈ l, x.2 ≤ v) : u + (l.map Prod.snd).sum ≤ (l.map Prod.fst).sum + v := by
  induction l generalizing u with
  | nil => simpa using huv
  | cons x l ih =>
    have := ih h.2 (hl x List.mem_cons_self) fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have := h.1
    simp only [List.map_cons, List.sum_cons]
    omega

private theorem trail_of_rising {u v : ℕ} {l : List Job} (h : Rising u l) (huv : u ≤ v)
    (hl : ∀ x ∈ l, x.2 ≤ v) (hs : (l.map Prod.fst).sum + v ≤ u + (l.map Prod.snd).sum) :
    Trail u l v := by
  induction l generalizing u with
  | nil => exact le_antisymm huv (by simpa using hs)
  | cons x l ih =>
    have hx := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, y.2 ≤ v := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have := rising_sum h.2 hx hl'
    have := h.1
    simp only [List.map_cons, List.sum_cons] at hs
    exact ⟨by omega, ih h.2 hx hl' (by omega)⟩


/-! ### Links -/

private def opened (h : ℕ) (l : List Job) : ℕ := l.countP (fun x => x.1 = h ∧ x.2 % 2 = 1)
private def linked (h : ℕ) (l : List Job) : ℕ := l.countP (fun x => x.1 ≠ h ∧ x.2 % 2 = 1)

private def late (h : ℕ) : List Job → ℕ
  | [] => 0
  | x :: l => (if x.1 = h then linked h l else 0) + late h l

private theorem opened_cons (h : ℕ) (x : Job) (l : List Job) :
    opened h (x :: l) = opened h l + if x.1 = h ∧ x.2 % 2 = 1 then 1 else 0 := by
  simp [opened, List.countP_cons]

private theorem linked_cons (h : ℕ) (x : Job) (l : List Job) :
    linked h (x :: l) = linked h l + if x.1 ≠ h ∧ x.2 % 2 = 1 then 1 else 0 := by
  simp [linked, List.countP_cons]

/-- A job goes from an odd number to an even number other than the hub `h`, or from an even
number to an odd number or to the hub. -/
private def Sound (h : ℕ) (x : Job) : Prop :=
  (x.1 % 2 = 1 → x.2 % 2 = 0 ∧ x.2 ≠ h) ∧ (x.1 % 2 = 0 → x.2 % 2 = 1 ∨ x.2 = h)

private theorem light_trail {h u : ℕ} (he : h % 2 = 0) {l : List Job} (hl : ∀ x ∈ l, Sound h x)
    (ht : Trail u l h) :
    light h l = 2 * (opened h l + linked h l) +
      if u = h then 0 else if u % 2 = 1 then 2 else 1 := by
  induction l generalizing u with
  | nil => cases ht; simp [light, opened, linked]
  | cons x l ih =>
    obtain ⟨rfl, ht⟩ := ht
    have hx := hl x List.mem_cons_self
    rw [light_cons, opened_cons, linked_cons, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ht]
    obtain ⟨h₁, h₂⟩ := hx
    split_ifs <;> omega

private theorem after_lower {h u : ℕ} (he : h % 2 = 0) {l : List Job} (hl : ∀ x ∈ l, Sound h x)
    (ht : Trail u l h) :
    opened h l * (opened h l + 1) + 2 * late h l ≤ after h l := by
  induction l generalizing u with
  | nil => simp [opened, late]
  | cons x l ih =>
    obtain ⟨rfl, ht⟩ := ht
    have hx := hl x List.mem_cons_self
    have hl' : ∀ y ∈ l, Sound h y := fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have ih := ih hl' ht
    have hc := light_trail he hl' ht
    obtain ⟨h₁, h₂⟩ := hx
    rw [opened_cons, late, after]
    by_cases hx : x.1 = h
    · rcases h₂ (hx ▸ he) with h₃ | h₃
      · have : x.2 ≠ h := by omega
        simp only [hx, h₃, this, and_self, ite_true, ite_false] at hc ⊢
        nlinarith
      · have : x.2 % 2 ≠ 1 := by omega
        simp only [hx, h₃, ite_true, he, zero_ne_one, and_false, ite_false] at hc ⊢
        nlinarith
    · simp only [hx, false_and, ite_false, Nat.add_zero, Nat.zero_add]
      exact ih

/-- The odd endpoints reached by jobs that do not start at the hub. -/
private def stops (h : ℕ) (l : List Job) : List ℕ :=
  (l.filter fun x => x.1 ≠ h ∧ x.2 % 2 = 1).map Prod.snd

private theorem stops_cons (h : ℕ) (x : Job) (l : List Job) :
    stops h (x :: l) = if x.1 ≠ h ∧ x.2 % 2 = 1 then x.2 :: stops h l else stops h l := by
  by_cases hx : x.1 ≠ h ∧ x.2 % 2 = 1 <;> simp [stops, hx]

private theorem stops_eq_nil {h : ℕ} {l : List Job} (hl : linked h l = 0) : stops h l = [] := by
  rw [stops, List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact List.countP_eq_zero.mp hl

/-- In a trail in which no job leaving the hub precedes a link, the links form a chain. -/
private theorem stops_chain {h : ℕ} (he : h % 2 = 0) (jobs : List Job) {l : List Job} {u : ℕ}
    (hl : ∀ x ∈ l, x ∈ jobs ∧ Sound h x ∧ (x.1 ≠ h → x.2 % 2 = 1 → x.1 = x.2 + 1))
    (ht : Trail u l h) (hz : late h l = 0) :
    (u = h → stops h l = []) ∧
    (u % 2 = 1 → (u :: stops h l).IsChain fun a b => (a, b + 1) ∈ jobs) ∧
    (u ≠ h → u % 2 = 0 → stops h l = [] ∨ ∃ v r, stops h l = v :: r ∧ u = v + 1 ∧
      (v :: r).IsChain fun a b => (a, b + 1) ∈ jobs) := by
  induction l generalizing u with
  | nil => simp [stops]
  | cons x l ih =>
    obtain ⟨rfl, ht⟩ := ht
    obtain ⟨hj, ⟨h₁, h₂⟩, h₃⟩ := hl x List.mem_cons_self
    rw [late, Nat.add_eq_zero_iff] at hz
    obtain ⟨i₁, i₂, i₃⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) ht hz.2
    rw [stops_cons]
    refine ⟨fun hx => ?_, fun hx => ?_, fun hn hx => ?_⟩
    · simp only [hx, ite_true] at hz
      simp [hx, stops_eq_nil hz.1]
    · obtain ⟨h₄, h₅⟩ := h₁ hx
      have : ¬(x.1 ≠ h ∧ x.2 % 2 = 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' this)]
      rcases i₃ h₅ h₄ with h₆ | ⟨v, r, h₆, h₇, h₈⟩
      · rw [h₆]; exact .singleton _
      · rw [h₆]
        exact .cons_cons (by rw [← h₇]; exact hj) h₈
    · rcases h₂ hx with h₄ | h₄
      · rw [ite_eq_left_iff.mpr (fun h' => absurd ⟨hn, h₄⟩ h')]
        exact .inr ⟨_, _, rfl, h₃ hn h₄, i₂ h₄⟩
      · left
        have : ¬(x.1 ≠ h ∧ x.2 % 2 = 1) := by omega
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' this)]
        exact i₁ h₄


/-! ### The jobs of the scheduling instance -/

private def exitV (i : ℕ) : ℕ := 2 * i + 5
private def entry (i : ℕ) : ℕ := 2 * i + 6

private def vertexJobs (h i : ℕ) : List Job :=
  [(3, entry i), (entry i, exitV i), (exitV i, 4), (h, 3), (4, h)]

private def arcJobs (h : ℕ) (e : ℕ × ℕ) : List Job :=
  [(exitV e.1, entry e.2), (h, exitV e.1), (entry e.2, h)]

private def jobs (h d s n : ℕ) (es : List (ℕ × ℕ)) : List Job :=
  [(1, entry s), (entry s, h)] ++ (List.range n).flatMap (vertexJobs h) ++
    es.flatMap (arcJobs h) ++ List.replicate d (h, h)

private def bulk (s n : ℕ) (es : List (ℕ × ℕ)) : ℕ :=
  2 * s + 7 + ((List.range n).map fun i => 4 * i + 18).sum +
    (es.map fun e => 2 * e.1 + 2 * e.2 + 11).sum

private theorem hubs_append (h : ℕ) (l m : List Job) : hubs h (l ++ m) = hubs h l + hubs h m :=
  List.countP_append ..

private theorem light_append (h : ℕ) (l m : List Job) :
    light h (l ++ m) = light h l + light h m := List.countP_append ..

private theorem opened_append (h : ℕ) (l m : List Job) :
    opened h (l ++ m) = opened h l + opened h m := List.countP_append ..

private theorem mass_append (h : ℕ) (l m : List Job) : mass h (l ++ m) = mass h l + mass h m := by
  simp [mass]

private theorem stops_append (h : ℕ) (l m : List Job) :
    stops h (l ++ m) = stops h l ++ stops h m := by
  simp [stops]

private structure Counts (h : ℕ) (l : List Job) (p c o b : ℕ) (v : List ℕ) : Prop where
  hubs : hubs h l = p
  light : light h l = c
  opened : opened h l = o
  mass : mass h l = b
  stops : stops h l = v
  sum : (l.map Prod.fst).sum = h * p + b

private theorem Counts.append {h : ℕ} {l m : List Job} {p c o b p' c' o' b' : ℕ} {v v' : List ℕ}
    (hl : Counts h l p c o b v) (hm : Counts h m p' c' o' b' v') :
    Counts h (l ++ m) (p + p') (c + c') (o + o') (b + b') (v ++ v') where
  hubs := by rw [hubs_append, hl.hubs, hm.hubs]
  light := by rw [light_append, hl.light, hm.light]
  opened := by rw [opened_append, hl.opened, hm.opened]
  mass := by rw [mass_append, hl.mass, hm.mass]
  stops := by rw [stops_append, hl.stops, hm.stops]
  sum := by rw [List.map_append, List.sum_append, hl.sum, hm.sum]; ring

private theorem counts_vertices {h : ℕ} (he : h % 2 = 0) (h4 : 4 < h) {l : List ℕ}
    (hl : ∀ i ∈ l, entry i < h) :
    Counts h (l.flatMap (vertexJobs h)) l.length (4 * l.length) l.length
      (l.map fun i => 4 * i + 18).sum (l.map exitV) := by
  induction l with
  | nil => constructor <;> rfl
  | cons i l ih =>
    have hi := hl i List.mem_cons_self
    have key : Counts h (vertexJobs h i) 1 4 1 (4 * i + 18) [exitV i] := by
      have h₁ : entry i ≠ h := by omega
      have h₂ : exitV i ≠ h := by unfold exitV; omega
      have h₃ : (3 : ℕ) ≠ h := by omega
      have h₄ : (4 : ℕ) ≠ h := by omega
      have h₅ : exitV i % 2 = 1 := by unfold exitV; omega
      have h₆ : entry i % 2 = 0 := by unfold entry; omega
      have e₁ : entry i = 2 * i + 6 := rfl
      have e₂ : exitV i = 2 * i + 5 := rfl
      constructor
      all_goals simp [vertexJobs, hubs, light, opened, mass, stops, h₁, h₂, h₃, h₄, h₅, h₆, he]
      all_goals omega
    have := key.append (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons]
    convert this using 1
    · simp [Nat.add_comm]
    · rw [List.length_cons]; ring
    · simp [Nat.add_comm]
    · simp
    · simp

private theorem counts_arcs {h : ℕ} (he : h % 2 = 0) {l : List (ℕ × ℕ)}
    (hl : ∀ e ∈ l, entry e.2 < h) :
    Counts h (l.flatMap (arcJobs h)) l.length (2 * l.length) l.length
      (l.map fun e => 2 * e.1 + 2 * e.2 + 11).sum [] := by
  induction l with
  | nil => constructor <;> rfl
  | cons e l ih =>
    have hi := hl e List.mem_cons_self
    have key : Counts h (arcJobs h e) 1 2 1 (2 * e.1 + 2 * e.2 + 11) [] := by
      have h₁ : entry e.2 ≠ h := by omega
      have h₂ : exitV e.1 ≠ h := by unfold exitV; omega
      have h₅ : exitV e.1 % 2 = 1 := by unfold exitV; omega
      have h₆ : entry e.2 % 2 = 0 := by unfold entry; omega
      have e₁ : entry e.2 = 2 * e.2 + 6 := rfl
      have e₂ : exitV e.1 = 2 * e.1 + 5 := rfl
      constructor
      all_goals simp [arcJobs, hubs, light, opened, mass, stops, h₁, h₂, h₅, h₆, he]
      all_goals omega
    have := key.append (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))
    rw [List.flatMap_cons]
    convert this using 1
    · simp [Nat.add_comm]
    · rw [List.length_cons]; ring
    · simp [Nat.add_comm]
    · simp
    · rfl

private theorem counts_pad {h : ℕ} (he : h % 2 = 0) (d : ℕ) :
    Counts h (List.replicate d (h, h)) d 0 0 0 [] := by
  induction d with
  | zero => constructor <;> rfl
  | succ d ih =>
    have key : Counts h [(h, h)] 1 0 0 0 [] := by
      constructor <;> simp [hubs, light, opened, mass, stops, he]
    have := key.append ih
    rwa [Nat.add_comm d 1, List.replicate_add]

private theorem bulk_bounds (s n : ℕ) (es : List (ℕ × ℕ)) :
    entry s < bulk s n es ∧ (∀ i ∈ List.range n, entry i < bulk s n es) ∧
      ∀ e ∈ es, entry e.2 < bulk s n es ∧ exitV e.1 < bulk s n es := by
  refine ⟨by unfold entry bulk; omega, fun i hi => ?_, fun e he => ?_⟩
  · have := List.single_le_sum (by simp) _ (List.mem_map_of_mem (f := fun i => 4 * i + 18) hi)
    unfold entry bulk
    omega
  · have := List.single_le_sum (by simp) _
      (List.mem_map_of_mem (f := fun e : ℕ × ℕ => 2 * e.1 + 2 * e.2 + 11) he)
    unfold entry exitV bulk
    constructor <;> omega

private theorem counts_jobs {h : ℕ} (he : h % 2 = 0) {s n : ℕ} {es : List (ℕ × ℕ)}
    (hb : bulk s n es ≤ h) (d : ℕ) :
    Counts h (jobs h d s n es) (n + es.length + d) (2 * (1 + 2 * n + es.length))
      (n + es.length) (bulk s n es) ((List.range n).map exitV) := by
  obtain ⟨hs, hv, ha⟩ := bulk_bounds s n es
  have key : Counts h [(1, entry s), (entry s, h)] 0 2 0 (2 * s + 7) [] := by
    have h₁ : entry s ≠ h := by omega
    have h₂ : (1 : ℕ) ≠ h := by omega
    have h₆ : entry s % 2 = 0 := by unfold entry; omega
    have e₁ : entry s = 2 * s + 6 := rfl
    constructor
    all_goals simp [hubs, light, opened, mass, stops, h₁, h₂, h₆, he]
    all_goals omega
  have h4 : 4 < h := by unfold entry at hs; omega
  have := ((key.append (counts_vertices he h4 fun i hi => (hv i hi).trans_le hb)).append
    (counts_arcs he fun e hm => (ha e hm).1.trans_le hb)).append (counts_pad he d)
  unfold jobs
  convert this using 1
  · simp
  · simp; ring
  · simp
  · rfl
  · simp


private theorem counts_perm {h : ℕ} {l m : List Job} {p c o b : ℕ} {v : List ℕ}
    (hl : Counts h l p c o b v) (hp : m.Perm l) :
    hubs h m = p ∧ light h m = c ∧ opened h m = o ∧ mass h m = b ∧ (stops h m).Perm v ∧
      (m.map Prod.fst).sum = h * p + b :=
  ⟨(hp.countP_eq _).trans hl.hubs, (hp.countP_eq _).trans hl.light,
    (hp.countP_eq _).trans hl.opened, ((hp.map _).sum_eq).trans hl.mass,
    ((hp.filter _).map _).trans (.of_eq hl.stops), ((hp.map _).sum_eq).trans hl.sum⟩

private theorem mem_jobs {h d s n : ℕ} {es : List (ℕ × ℕ)} {x : Job} :
    x ∈ jobs h d s n es ↔ x = (1, entry s) ∨ x = (entry s, h) ∨
      (∃ i < n, x = (3, entry i) ∨ x = (entry i, exitV i) ∨ x = (exitV i, 4) ∨ x = (h, 3) ∨
        x = (4, h)) ∨
      (∃ e ∈ es, x = (exitV e.1, entry e.2) ∨ x = (h, exitV e.1) ∨ x = (entry e.2, h)) ∨
      (d ≠ 0 ∧ x = (h, h)) := by
  simp [jobs, vertexJobs, arcJobs, List.mem_flatMap]

private theorem sum_snd_jobs (h d s n : ℕ) (es : List (ℕ × ℕ)) :
    1 + ((jobs h d s n es).map Prod.snd).sum = ((jobs h d s n es).map Prod.fst).sum + h := by
  have hv (l : List ℕ) : ((l.flatMap (vertexJobs h)).map Prod.snd).sum =
      ((l.flatMap (vertexJobs h)).map Prod.fst).sum := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp only [vertexJobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  have ha : ((es.flatMap (arcJobs h)).map Prod.snd).sum =
      ((es.flatMap (arcJobs h)).map Prod.fst).sum := by
    induction es with
    | nil => rfl
    | cons e l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
      simp only [arcJobs, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
  simp only [jobs, List.map_append, List.sum_append, hv, ha, List.map_replicate, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

private theorem sound_jobs {h d s n : ℕ} {es : List (ℕ × ℕ)} (he : h % 2 = 0)
    (hb : bulk s n es ≤ h) : ∀ x ∈ jobs h d s n es, Sound h x ∧ x.2 ≤ h ∧ 1 ≤ x.1 ∧
      (x.1 ≠ h → x.1 ≤ bulk s n es) ∧ (x.1 ≠ h → x.2 % 2 = 1 → x.1 = x.2 + 1) := by
  obtain ⟨hs, hv, ha⟩ := bulk_bounds s n es
  have h7 : 7 ≤ bulk s n es := by unfold bulk; omega
  intro x hx
  rw [mem_jobs] at hx
  unfold Sound
  rcases hx with rfl | rfl | ⟨i, hi, hx⟩ | ⟨e, hm, hx⟩ | ⟨-, rfl⟩
  · dsimp only [entry] at *; omega
  · dsimp only [entry] at *; omega
  · have := hv i (List.mem_range.mpr hi)
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> dsimp only [entry, exitV] at * <;> omega
  · obtain ⟨h₁, h₂⟩ := ha e hm
    rcases hx with rfl | rfl | rfl <;> dsimp only [entry, exitV] at * <;> omega
  · dsimp only at *; omega

private theorem start_arc {h d s n v : ℕ} {es : List (ℕ × ℕ)} (hh : 1 < h)
    (hv : (1, entry v) ∈ jobs h d s n es) : v = s := by
  rw [mem_jobs] at hv
  simp only [Prod.mk.injEq, entry, exitV] at hv
  rcases hv with hv | hv | ⟨i, -, hv⟩ | ⟨e, -, hv⟩ | ⟨-, hv⟩ <;> omega

private theorem inner_arc {h d s n u v : ℕ} {es : List (ℕ × ℕ)} (he : h % 2 = 0)
    (hv : (exitV u, entry v) ∈ jobs h d s n es) : (u, v) ∈ es := by
  rw [mem_jobs] at hv
  simp only [Prod.mk.injEq, entry, exitV] at hv
  rcases hv with hv | hv | ⟨i, -, hv⟩ | ⟨e, hm, hv⟩ | ⟨-, hv⟩
  · omega
  · omega
  · omega
  · have h₇ : u = e.1 ∧ v = e.2 := by omega
    rwa [h₇.1, h₇.2]
  · omega

private def hub (b : ℕ) : ℕ := 2 * (b + 1) * ((b + 1) * (b + 1))
private def pad (b : ℕ) : ℕ := (hub b + 1) * ((b + 1) * (b + 1))
private def bound (b r c : ℕ) : ℕ :=
  hub b * (tri (r + pad b + 1) + r * (r + 1)) + (r + pad b + c + 1) * b

private theorem after_le {b r c a w z : ℕ} (hr : r ≤ b) (hc : c ≤ b)
    (h₁ : hub b * tri (r + pad b) + (r + pad b) * b + hub b * a ≤ w + b * a)
    (h₂ : w ≤ z)
    (h₃ : z + (hub b * (r + pad b) + b + hub b) ≤ bound b r c + 1) : a ≤ r * (r + 1) := by
  by_contra ha
  have ha : r * (r + 1) + 1 ≤ a := by omega
  unfold bound at h₃
  rw [tri] at h₃
  generalize pad b = d at *
  generalize tri (r + d) = t at *
  have hbig : b * (r * (r + 1) + 1 + c) + 1 < hub b := by
    have : r * (r + 1) ≤ b * (b + 1) := Nat.mul_le_mul hr (by omega)
    have := Nat.mul_le_mul_left b (show r * (r + 1) + 1 + c ≤ b * (b + 1) + 1 + b by omega)
    unfold hub
    nlinarith
  have hle : b ≤ hub b := by
    have := Nat.le_mul_of_pos_right b (show 0 < r * (r + 1) + 1 + c by omega)
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le ha
  generalize hub b = g at *
  subst hk hj
  nlinarith [Nat.zero_le (k * j)]

private theorem no_loss {b r c a w z : ℕ} (hr : r ≤ b) (hc : c ≤ b) (ha : a ≤ r * (r + 1))
    (h₁ : hub b * tri (r + pad b) + (r + pad b) * b + hub b * a ≤ w + b * a)
    (h₂ : w + (r + pad b) ≤ z + a)
    (h₃ : z + (hub b * (r + pad b) + b + hub b) ≤ bound b r c + 1) : False := by
  unfold bound at h₃
  rw [tri] at h₃
  have hle : b + 2 ≤ hub b := by unfold hub; nlinarith [Nat.zero_le (b * b * b)]
  have hpad : hub b * (r * (r + 1)) + c * b + 1 + r * (r + 1) < pad b := by
    have h₄ : r * (r + 1) ≤ b * (b + 1) := Nat.mul_le_mul hr (by omega)
    have h₅ := Nat.mul_le_mul_left (hub b + 1) h₄
    have h₆ : c * b ≤ b * b := Nat.mul_le_mul_right b hc
    have h₇ := Nat.mul_le_mul_right (b + 1) hle
    unfold pad
    nlinarith
  have h₇ : b * a ≤ hub b * a := Nat.mul_le_mul_right a (by omega)
  generalize pad b = d at *
  generalize tri (r + d) = t at *
  generalize hub b = g at *
  nlinarith


private theorem bulk_ge (s n : ℕ) (es : List (ℕ × ℕ)) :
    18 * n + 11 * es.length + 7 ≤ bulk s n es := by
  simp [bulk, List.sum_map_add]
  omega

private theorem hub_even (b : ℕ) : hub b % 2 = 0 := by
  unfold hub
  rw [Nat.mul_assoc]
  exact Nat.mul_mod_right ..

private theorem le_hub (b : ℕ) : b ≤ hub b := by
  unfold hub
  nlinarith [Nat.zero_le (b * b * b)]

/-- The jobs of the scheduling instance for the start vertex `s`, the vertices `0, …, n - 1`
and the arcs `es`. -/
private def target (s n : ℕ) (es : List (ℕ × ℕ)) : List Job :=
  jobs (hub (bulk s n es)) (pad (bulk s n es)) s n es

private def budget (s n : ℕ) (es : List (ℕ × ℕ)) : ℕ :=
  bound (bulk s n es) (n + es.length) (2 * (1 + 2 * n + es.length))

private theorem path_of_order {s n : ℕ} (hn : 0 < n) {es : List (ℕ × ℕ)} {l : List Job}
    (hp : l.Perm (target s n es))
    (hc : cost 1 l + ((target s n es).map Prod.snd).sum ≤ budget s n es) :
    ∃ q : List ℕ, q.Perm (List.range n) ∧ q.head? = some s ∧
      q.IsChain fun u v => (u, v) ∈ es := by
  unfold target budget at *
  have hbig := bulk_ge s n es
  have hle := le_hub (bulk s n es)
  have he := hub_even (bulk s n es)
  have hsnd := sum_snd_jobs (hub (bulk s n es)) (pad (bulk s n es)) s n es
  have hjob := sound_jobs (d := pad (bulk s n es)) he hle
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := counts_perm (counts_jobs he hle (pad (bulk s n es))) hp
  have hfst := (counts_jobs he hle (pad (bulk s n es))).sum
  have hmem : ∀ x ∈ l, x ∈ jobs (hub (bulk s n es)) (pad (bulk s n es)) s n es :=
    fun x hx => hp.mem_iff.mp hx
  generalize hb : bulk s n es = b at *
  have low := load_lower (h := hub b) (V := b) fun x hx => (hjob x (hmem x hx)).2.2.2.1
  rw [h₁, h₄] at low
  have ha := after_le (b := b) (r := n + es.length) (c := 2 * (1 + 2 * n + es.length))
    (by omega) (by omega) low (load_le_cost 1 l) (by omega)
  have hrise : Rising 1 l := by
    rcases rising_or (h := hub b) (b := 1) (l := l) (by omega)
      fun x hx => (hjob x (hmem x hx)).2.1 with h | ⟨-, h⟩
    · exact h
    · rw [h₁] at h
      exact (no_loss (c := 2 * (1 + 2 * n + es.length)) (by omega) (by omega) ha low h
        (by omega)).elim
  have htrail : Trail 1 l (hub b) := trail_of_rising hrise (by omega)
    (fun x hx => (hjob x (hmem x hx)).2.1) (by
      have := (hp.map Prod.snd).sum_eq
      omega)
  have hlate := after_lower he (fun x hx => (hjob x (hmem x hx)).1) htrail
  rw [h₃] at hlate
  have hchain := (stops_chain he (jobs (hub b) (pad b) s n es) (fun x hx => ⟨hmem x hx,
    (hjob x (hmem x hx)).1, (hjob x (hmem x hx)).2.2.2.2⟩) htrail (by omega)).2.1 rfl
  let g : ℕ → ℕ := fun v => (v - 5) / 2
  have hg (v : ℕ) : g (exitV v) = v := by simp only [g, exitV]; omega
  have hq : ((stops (hub b) l).map g).Perm (List.range n) := by
    have := h₅.map g
    rwa [List.map_map, show g ∘ exitV = id from funext hg, List.map_id] at this
  have hs : stops (hub b) l = ((stops (hub b) l).map g).map exitV := by
    rw [List.map_map]
    refine (List.map_id _).symm.trans (List.map_congr_left fun v hv => ?_)
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (h₅.mem_iff.mp hv)
    simp [hg]
  generalize (stops (hub b) l).map g = q at hq hs
  rw [hs] at hchain
  refine ⟨q, hq, ?_, ?_⟩
  · cases q with
    | nil => simp at hq; omega
    | cons v q =>
      rw [List.head?_cons, start_arc (by omega) (List.isChain_cons_cons.mp hchain).1]
  · exact ((List.isChain_map exitV).mp hchain.tail).imp fun u v h => inner_arc he h


/-! ### Orders from paths -/

private theorem Trail.append {u v w : ℕ} {l m : List Job} (hl : Trail u l v) (hm : Trail v m w) :
    Trail u (l ++ m) w := by
  induction l generalizing u with
  | nil => cases hl; exact hm
  | cons x l ih => exact ⟨hl.1, ih hl.2⟩

/-- The first phase: visit the vertices in the given order, then return to the hub. -/
private def spine (h : ℕ) : ℕ → List ℕ → List Job
  | u, [] => [(u, 4), (4, h)]
  | u, v :: q => (u, entry v) :: (entry v, exitV v) :: spine h (exitV v) q

private def steps : ℕ → List ℕ → List Job
  | u, [] => [(u, 4)]
  | u, v :: q => (u, entry v) :: steps (exitV v) q

private def rounds (h : ℕ) (l : List Job) : List Job :=
  l.flatMap fun x => [(h, x.1), x, (x.2, h)]

private theorem trail_spine (h u : ℕ) (q : List ℕ) : Trail u (spine h u q) h := by
  induction q generalizing u with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons v q ih => exact ⟨rfl, rfl, ih _⟩

private theorem trail_rounds (h : ℕ) (l : List Job) : Trail h (rounds h l) h := by
  induction l with
  | nil => rfl
  | cons x l ih => exact ⟨rfl, rfl, rfl, ih⟩

private theorem trail_pad (h d : ℕ) : Trail h (List.replicate d (h, h)) h := by
  induction d with
  | zero => rfl
  | succ d ih => exact ⟨rfl, ih⟩

private theorem count_spine (h u : ℕ) (q : List ℕ) (x : Job) :
    (spine h u q).count x = (steps u q).count x +
      (q.map fun v => (entry v, exitV v)).count x + ([4].map (·, h)).count x := by
  induction q generalizing u with
  | nil => simp [spine, steps, List.count_cons]; omega
  | cons v q ih => simp only [spine, steps, List.map_cons, List.count_cons, ih]; omega

private theorem count_rounds (h : ℕ) (l : List Job) (x : Job) :
    (rounds h l).count x = ((l.map Prod.fst).map (h, ·)).count x + l.count x +
      ((l.map Prod.snd).map (·, h)).count x := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [rounds, List.flatMap_cons, List.count_append, ← rounds, ih]
    simp only [List.map_cons, List.count_cons, List.count_nil]
    omega

private theorem map_fst_steps (u : ℕ) (q : List ℕ) :
    (steps u q).map Prod.fst = u :: q.map fun v => exitV v := by
  induction q generalizing u with
  | nil => rfl
  | cons v q ih => simp [steps, ih]

private theorem map_snd_steps (u : ℕ) (q : List ℕ) :
    (steps u q).map Prod.snd = (q.map fun v => entry v) ++ [4] := by
  induction q generalizing u with
  | nil => rfl
  | cons v q ih => simp [steps, ih]

/-- The jobs that neither start nor end at the hub, apart from the links. -/
private def tracks (s n : ℕ) (es : List (ℕ × ℕ)) : List Job :=
  (1, entry s) :: ((List.range n).map (fun i => (3, entry i)) ++
    (List.range n).map (fun i => (exitV i, 4)) ++ es.map fun e => (exitV e.1, entry e.2))

private def starts (n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).map (fun _ => 3) ++ es.map fun e => exitV e.1

private def ends (s n : ℕ) (es : List (ℕ × ℕ)) : List ℕ :=
  entry s :: ((List.range n).map (fun _ => 4) ++ es.map fun e => entry e.2)

private theorem count_jobs (h d s n : ℕ) (es : List (ℕ × ℕ)) (x : Job) :
    (jobs h d s n es).count x = (tracks s n es).count x +
      ((List.range n).map fun v => (entry v, exitV v)).count x +
      ((starts n es).map (h, ·)).count x + ((ends s n es).map (·, h)).count x +
      (List.replicate d (h, h)).count x := by
  have hv (l : List ℕ) : (l.flatMap (vertexJobs h)).count x =
      (l.map fun i => (3, entry i)).count x + (l.map fun v => (entry v, exitV v)).count x +
      (l.map fun i => (exitV i, 4)).count x + (l.map fun _ => (h, 3)).count x +
      (l.map fun _ => (4, h)).count x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.count_append, ih, vertexJobs, List.map_cons,
        List.count_cons, List.count_nil]
      omega
  have ha (l : List (ℕ × ℕ)) : (l.flatMap (arcJobs h)).count x =
      (l.map fun e => (exitV e.1, entry e.2)).count x + (l.map fun e => (h, exitV e.1)).count x +
      (l.map fun e => (entry e.2, h)).count x := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.flatMap_cons, List.count_append, ih, arcJobs, List.map_cons,
        List.count_cons, List.count_nil]
      omega
  simp only [jobs, tracks, starts, ends, List.count_append, hv, ha, List.map_append, List.map_map,
    List.map_cons, List.count_cons, List.count_nil, Function.comp_def]
  omega


private theorem steps_subset {t : List Job} {q : List ℕ} {u : ℕ} (h₀ : q = [] → (u, 4) ∈ t)
    (h₁ : ∀ v, q.head? = some v → (u, entry v) ∈ t)
    (hc : q.IsChain fun a b => (exitV a, entry b) ∈ t) (h₂ : ∀ v ∈ q, (exitV v, 4) ∈ t) :
    ∀ x ∈ steps u q, x ∈ t := by
  induction q generalizing u with
  | nil => simpa [steps] using h₀
  | cons v q ih =>
    rw [steps, List.forall_mem_cons]
    refine ⟨h₁ v rfl, ih (fun _ => h₂ v List.mem_cons_self) (fun w hw => ?_) hc.tail
      fun w hw => h₂ w (List.mem_cons_of_mem _ hw)⟩
    cases q with
    | nil => simp at hw
    | cons z q => cases hw; exact (List.isChain_cons_cons.mp hc).1

private theorem after_spine {h : ℕ} (he : h % 2 = 0) (h4 : 4 < h) {q : List ℕ} {u : ℕ}
    (hu : u % 2 = 1) (hq : ∀ v ∈ q, entry v < h) (m : List Job) :
    after h (spine h u q ++ m) = after h m := by
  induction q generalizing u with
  | nil =>
    have h₁ : u ≠ h := by omega
    have h₂ : 4 ≠ h := by omega
    simp [spine, after, h₁, h₂]
  | cons v q ih =>
    have h₁ : u ≠ h := by omega
    have h₂ : entry v ≠ h := (hq v List.mem_cons_self).ne
    simp only [spine, List.cons_append, after, h₁, h₂, ite_false, Nat.zero_add]
    exact ih (by unfold exitV; omega) fun w hw => hq w (List.mem_cons_of_mem _ hw)

private theorem after_rounds {h : ℕ} {l : List Job} (hl : ∀ x ∈ l, x.1 ≠ h ∧ x.2 ≠ h) (d : ℕ) :
    light h (rounds h l ++ List.replicate d (h, h)) = 2 * l.length ∧
      after h (rounds h l ++ List.replicate d (h, h)) = l.length * (l.length + 1) := by
  induction l with
  | nil =>
    have hz : light h (List.replicate d (h, h)) = 0 := by simp [light]
    refine ⟨hz, ?_⟩
    clear hz
    induction d with
    | zero => rfl
    | succ d ih =>
      have hz : light h (List.replicate d (h, h)) = 0 := by simp [light]
      simp only [rounds, List.flatMap_nil, List.nil_append, List.length_nil, zero_mul] at ih ⊢
      simp [List.replicate_succ, after, hz, ih]
  | cons x l ih =>
    obtain ⟨h₁, h₂⟩ := hl x List.mem_cons_self
    obtain ⟨i₁, i₂⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    have hr : rounds h (x :: l) ++ List.replicate d (h, h) =
        (h, x.1) :: x :: (x.2, h) :: (rounds h l ++ List.replicate d (h, h)) := rfl
    rw [hr]
    simp only [after, light_cons, h₁, h₂, i₁, i₂, ite_true, ite_false, List.length_cons]
    constructor <;> ring

private theorem order_of_path {s n : ℕ} {es : List (ℕ × ℕ)} {q : List ℕ}
    (hq : q.Perm (List.range n)) (hs : q.head? = some s) (hc : q.IsChain fun u v => (u, v) ∈ es) :
    ∃ l : List Job, l.Perm (target s n es) ∧ Trail 1 l (hub (bulk s n es)) ∧
      load l + ((target s n es).map Prod.snd).sum ≤ budget s n es := by
  have hsub : ∀ x ∈ steps 1 q, x ∈ tracks s n es := by
    refine steps_subset (fun h => by simp [h] at hs) (fun v hv => ?_) (hc.imp fun u v h => ?_)
      fun v hv => ?_
    · rw [hs, Option.some.injEq] at hv
      simp [tracks, hv]
    · simp only [tracks, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inr ⟨(u, v), h, rfl⟩)
    · simp only [tracks, List.mem_cons, List.mem_append, List.mem_map]
      exact .inr (.inl (.inr ⟨v, hq.mem_iff.mp hv, rfl⟩))
  have hinj : Function.Injective exitV := fun a b h => by unfold exitV at h; omega
  have hnd : (steps 1 q).Nodup := by
    refine List.Nodup.of_map Prod.fst ?_
    rw [map_fst_steps, List.nodup_cons]
    exact ⟨by simp [exitV], (hq.nodup_iff.mpr List.nodup_range).map hinj⟩
  obtain ⟨m, hm, hsl⟩ := List.subperm_of_subset hnd hsub
  obtain ⟨rest, hrest⟩ := hsl.exists_perm_append
  replace hrest := hrest.trans (hm.append_right rest)
  have hf : (rest.map Prod.fst).Perm (starts n es) := by
    rw [List.perm_iff_count]
    intro y
    have h₁ := (hrest.map Prod.fst).count_eq y
    have h₂ := (hq.map fun v => exitV v).count_eq y
    simp only [List.map_append, map_fst_steps, tracks, List.map_cons, List.map_map, starts,
      List.count_append, List.count_cons, Function.comp_def] at h₁ h₂ ⊢
    omega
  have hg : (rest.map Prod.snd ++ [4]).Perm (ends s n es) := by
    rw [List.perm_iff_count]
    intro y
    have h₁ := (hrest.map Prod.snd).count_eq y
    have h₂ := (hq.map fun v => entry v).count_eq y
    simp only [List.map_append, map_snd_steps, tracks, List.map_cons, List.map_map, ends,
      List.count_append, List.count_cons, List.count_nil, Function.comp_def] at h₁ h₂ ⊢
    omega
  have hlen : rest.length = n + es.length := by
    have := hf.length_eq
    simpa [starts] using this
  have hbig := bulk_ge s n es
  have hle := le_hub (bulk s n es)
  have he := hub_even (bulk s n es)
  have hsnd := sum_snd_jobs (hub (bulk s n es)) (pad (bulk s n es)) s n es
  have hbounds := bulk_bounds s n es
  have hcounts := counts_jobs he hle (pad (bulk s n es))
  have hfst := hcounts.sum
  unfold target budget
  generalize bulk s n es = b at *
  have hends : ∀ x ∈ rest, x.1 ≠ hub b ∧ x.2 ≠ hub b := by
    intro x hx
    have h₁ : x ∈ tracks s n es := hrest.mem_iff.mpr (List.mem_append_right _ hx)
    simp only [tracks, List.mem_cons, List.mem_append, List.mem_map, List.mem_range] at h₁
    rcases h₁ with rfl | (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨e, he', rfl⟩
    · exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have := hbounds.2.1 i (List.mem_range.mpr hi)
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
    · have := hbounds.2.1 i (List.mem_range.mpr hi)
      exact ⟨by dsimp only [exitV]; omega, by dsimp only; omega⟩
    · have := hbounds.2.2 e he'
      exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  let l := spine (hub b) 1 q ++ (rounds (hub b) rest ++ List.replicate (pad b) (hub b, hub b))
  have hp : l.Perm (jobs (hub b) (pad b) s n es) := by
    rw [List.perm_iff_count]
    intro x
    have h₁ := hrest.count_eq x
    have h₂ := (hq.map fun v => (entry v, exitV v)).count_eq x
    have h₃ := (hf.map (hub b, ·)).count_eq x
    have h₄ := (hg.map (·, hub b)).count_eq x
    rw [List.map_append] at h₄
    simp only [l, List.count_append, count_spine, count_rounds, count_jobs] at h₁ h₂ h₃ h₄ ⊢
    omega
  refine ⟨l, hp, (trail_spine _ _ _).append ((trail_rounds _ _).append (trail_pad _ _)), ?_⟩
  obtain ⟨h₁, h₂, -, h₄, -, -⟩ := counts_perm hcounts hp
  have hup := load_upper (hub b) l
  have hafter : after (hub b) l = (n + es.length) * (n + es.length + 1) := by
    rw [after_spine he (by omega) rfl fun v hv => ?_, (after_rounds hends _).2, hlen]
    have := hbounds.2.1 v (hq.mem_iff.mp hv)
    omega
  have htotal := hubs_add_light (hub b) l
  rw [h₁, h₂] at htotal
  rw [h₁, h₄, hafter, ← htotal] at hup
  unfold bound
  rw [tri]
  nlinarith


/-! ### Schedules -/

open NoWaitFlowShopScheduling NoWaitFlowShopMeanFlowTime

private abbrev flowShop (l : List Job) (k : ℕ) : NoWaitFlowShopSchedulingInstance :=
  (2, l.map fun x => [x.1, x.2], k)

/-- An entry is a job with the time at which it passes to the second processor. -/
private abbrev Entry := ℕ × Job

private def Apart (x y : Entry) : Prop :=
  x.1 ≠ y.1 ∧ (x.1 < y.1 → x.1 + max x.2.2 y.2.1 ≤ y.1) ∧
    (y.1 < x.1 → y.1 + max y.2.2 x.2.1 ≤ x.1)

private theorem Apart.symm {x y : Entry} (h : Apart x y) : Apart y x := ⟨h.1.symm, h.2.2, h.2.1⟩

private theorem Apart.cases {x y : Entry} (h : Apart x y) :
    (x.1 + x.2.2 ≤ y.1 ∧ x.1 + y.2.1 ≤ y.1) ∨ (y.1 + y.2.2 ≤ x.1 ∧ y.1 + x.2.1 ≤ x.1) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases Nat.lt_or_gt_of_ne h₁ with h | h
  · have := h₂ h; exact .inl ⟨by omega, by omega⟩
  · have := h₃ h; exact .inr ⟨by omega, by omega⟩

private theorem taskLength_flowShop {js : List Job} {k : ℕ} (j : Fin (flowShop js k).2.1.length)
    (hj : j.1 < js.length) :
    taskLength (flowShop js k) 0 j = js[j.1].1 ∧ taskLength (flowShop js k) 1 j = js[j.1].2 := by
  simp [taskLength]

private theorem entries_of_feasible {k : ℕ} {js : List Job}
    (h : NoWaitFlowShopMeanFlowTimeFeasible (flowShop js k)) :
    ∃ l : List Entry, l.map Prod.snd = js ∧ l.Pairwise Apart ∧ (∀ x ∈ l, x.2.1 ≤ x.1) ∧
      (l.map fun x => x.1 + x.2.2).sum ≤ k := by
  obtain ⟨σ, ⟨⟨hinj, hsep, -, -⟩, -⟩, hwait, hsum⟩ := h
  have hm : (flowShop js k).2.1.length = js.length := by simp
  let J := Fin (flowShop js k).2.1.length
  have hlt (j : J) : j.1 < js.length := hm ▸ j.2
  let x (j : J) : Entry := (σ 1 j, js[j.1]'(hlt j))
  have hw (j : J) : σ 1 j = σ 0 j + js[j.1].1 := by
    rw [← (taskLength_flowShop j (hlt j)).1]
    exact hwait j 0 1 rfl
  have hb (j : J) : taskLength (flowShop js k) 1 j = js[j.1].2 := (taskLength_flowShop j (hlt j)).2
  have ha (j : J) : taskLength (flowShop js k) 0 j = js[j.1].1 := (taskLength_flowShop j (hlt j)).1
  have apart (i j : J) (hij : i ≠ j) : Apart (x i) (x j) := by
    have h₁ := (hinj 1).ne hij
    have h₀ := (hinj 0).ne hij
    have s₁ := hsep 1 j i
    have s₂ := hsep 1 i j
    have s₃ := hsep 0 j i
    have s₄ := hsep 0 i j
    rw [hb] at s₁ s₂
    rw [ha] at s₃ s₄
    have := hw i
    have := hw j
    simp only [Apart, x, ne_eq]
    refine ⟨h₁, fun hl => ?_, fun hl => ?_⟩
    · have : σ 0 i < σ 0 j := by omega
      omega
    · have : σ 0 j < σ 0 i := by omega
      omega
  refine ⟨List.ofFn x, ?_, ?_, ?_, ?_⟩
  · apply List.ext_getElem (by simp [hm])
    intro i h₁ h₂
    simp [x]
  · rw [List.pairwise_ofFn]
    exact fun i j hij => apart i j hij.ne
  · intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have := hw j
    simp only [x]
    omega
  · have h₁ := hsum 1 rfl
    simp only [hb] at h₁
    rw [List.map_ofFn, List.sum_ofFn]
    exact h₁

private theorem feasible_of_entries {k : ℕ} {l : List Entry} (hpos : ∀ x ∈ l, 1 ≤ x.2.1)
    (hp : l.Pairwise Apart) (hl : ∀ x ∈ l, x.2.1 ≤ x.1)
    (hk : (l.map fun x => x.1 + x.2.2).sum ≤ k) :
    NoWaitFlowShopMeanFlowTimeFeasible (flowShop (l.map Prod.snd) k) := by
  have hm : (flowShop (l.map Prod.snd) k).2.1.length = l.length := by simp
  let J := Fin (flowShop (l.map Prod.snd) k).2.1.length
  have hlt (j : J) : j.1 < l.length := hm ▸ j.2
  let x (j : J) : Entry := l[j.1]'(hlt j)
  have hmem (j : J) : x j ∈ l := List.getElem_mem _
  have ha (j : J) : taskLength (flowShop (l.map Prod.snd) k) 0 j = (x j).2.1 := by
    simp [taskLength, x]
  have hb (j : J) : taskLength (flowShop (l.map Prod.snd) k) 1 j = (x j).2.2 := by
    simp [taskLength, x]
  have apart (i j : J) (hij : i ≠ j) : Apart (x i) (x j) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact List.pairwise_iff_getElem.mp hp _ _ (hlt i) (hlt j) h
    · exact (List.pairwise_iff_getElem.mp hp _ _ (hlt j) (hlt i) h).symm
  have hle (j : J) : (x j).1 + (x j).2.2 ≤ k := by
    refine le_trans ?_ hk
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem (hmem j))
  let σ : Fin 2 → J → ℕ := fun p j => if p = 0 then (x j).1 - (x j).2.1 else (x j).1
  have h0 (j : J) : σ 0 j = (x j).1 - (x j).2.1 := rfl
  have h1 (j : J) : σ 1 j = (x j).1 := rfl
  have hpos' (j : J) := hpos _ (hmem j)
  have hl' (j : J) := hl _ (hmem j)
  refine ⟨σ, ⟨⟨fun p => ?_, fun p i j hij => ?_, fun j p q hpq => ?_, fun p j => ?_⟩,
    fun j p q hpq => ?_⟩, fun j p q hpq => ?_, fun p hp => ?_⟩
  · intro i j hij
    by_contra hne
    have := hpos' i
    have := hpos' j
    have := hl' i
    have := hl' j
    match p with
    | 0 => rw [h0, h0] at hij; rcases (apart i j hne).cases with h | h <;> omega
    | 1 => rw [h1, h1] at hij; rcases (apart i j hne).cases with h | h <;> omega
  · by_cases he : i = j
    · subst he; omega
    have := hpos' i
    have := hpos' j
    have := hl' i
    have := hl' j
    match p with
    | 0 =>
      rw [h0, h0] at hij; rw [h0, h0, ha]
      rcases (apart i j he).cases with h | h <;> omega
    | 1 =>
      rw [h1, h1] at hij; rw [h1, h1, hb]
      rcases (apart i j he).cases with h | h <;> omega
  · rw [Set.Ico_disjoint_Ico]
    have := hl' j
    match p, q with
    | 0, 0 => exact absurd rfl hpq
    | 0, 1 => rw [h0, h1, ha, hb]; omega
    | 1, 0 => rw [h0, h1, ha, hb]; omega
    | 1, 1 => exact absurd rfl hpq
  · have := hle j
    have := hl' j
    change _ ≤ k
    match p with
    | 0 => rw [h0, ha]; omega
    | 1 => rw [h1, hb]; omega
  · have := hl' j
    match p, q with
    | 0, 0 => simp at hpq
    | 0, 1 => rw [h0, h1, ha]; omega
    | 1, 0 => simp at hpq
    | 1, 1 => simp at hpq
  · have := hl' j
    match p, q with
    | 0, 0 => simp at hpq
    | 0, 1 => rw [h0, h1, ha]; omega
    | 1, 0 => simp at hpq
    | 1, 1 => simp at hpq
  · match p with
    | 0 => simp at hp
    | 1 =>
      simp only [h1, hb]
      refine le_trans (le_of_eq ?_) hk
      rw [← Fin.sum_univ_fun_getElem]
      exact Fintype.sum_equiv (finCongr hm) _ _ fun j => rfl

/-- Start each job as early as the previous one allows. -/
private def place : ℕ → ℕ → List Job → List Entry
  | _, _, [] => []
  | t, b, x :: l => (t + max b x.1, x) :: place (t + max b x.1) x.2 l

private theorem map_snd_place (t b : ℕ) (l : List Job) : (place t b l).map Prod.snd = l := by
  induction l generalizing t b with
  | nil => rfl
  | cons x l ih => simp [place, ih]

private theorem place_lower (t b : ℕ) (l : List Job) :
    ∀ y ∈ place t b l, t + max b y.2.1 ≤ y.1 := by
  induction l generalizing t b with
  | nil => simp [place]
  | cons x l ih =>
    intro y hy
    simp only [place, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact le_rfl
    · have := ih _ _ y hy
      omega

private theorem pairwise_place {t b : ℕ} {l : List Job} (hpos : ∀ x ∈ l, 1 ≤ x.1) :
    (place t b l).Pairwise Apart := by
  induction l generalizing t b with
  | nil => exact .nil
  | cons x l ih =>
    refine List.pairwise_cons.mpr
      ⟨fun y hy => ?_, ih fun z hz => hpos z (List.mem_cons_of_mem _ hz)⟩
    have h₁ := place_lower _ _ _ y hy
    have h₂ : 1 ≤ y.2.1 := hpos y.2 (List.mem_cons_of_mem _ (by
      rw [← map_snd_place (t + max b x.1) x.2 l]
      exact List.mem_map_of_mem hy))
    refine ⟨by dsimp only; omega, fun _ => h₁, fun h => by dsimp only at h; omega⟩

private theorem sum_place (t b : ℕ) (l : List Job) :
    ((place t b l).map Prod.fst).sum = t * l.length + cost b l := by
  induction l generalizing t b with
  | nil => simp [place, cost]
  | cons x l ih =>
    simp only [place, List.map_cons, List.sum_cons, ih, cost, List.length_cons]
    ring

private theorem cost_le_entries (t b : ℕ) (l : List Entry) (hl : ∀ y ∈ l, t + max b y.2.1 ≤ y.1)
    (hp : l.Pairwise fun x y => x.1 + max x.2.2 y.2.1 ≤ y.1) :
    t * l.length + cost b (l.map Prod.snd) ≤ (l.map Prod.fst).sum := by
  induction l generalizing t b with
  | nil => simp [cost]
  | cons x r ih =>
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.mp hp
    have h₃ := ih x.1 x.2.2 h₁ h₂
    have h₄ := Nat.mul_le_mul_right (r.length + 1) (hl x List.mem_cons_self)
    simp only [List.map_cons, cost, List.sum_cons, List.length_cons, List.length_map] at h₃ h₄ ⊢
    nlinarith

private theorem lift_perm {l : List Entry} {js : List Job} (h : (l.map Prod.snd).Perm js) :
    ∃ m : List Entry, m.Perm l ∧ m.map Prod.snd = js := by
  have hc : Relation.Comp (List.Forall₂ fun (e : Entry) (j : Job) => e.2 = j) List.Perm l js :=
    ⟨l.map Prod.snd, List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun _ _ => rfl), h⟩
  rw [List.forall₂_comp_perm_eq_perm_comp_forall₂] at hc
  obtain ⟨m, hm, hf⟩ := hc
  refine ⟨m, hm.symm, ?_⟩
  rw [← List.forall₂_eq_eq_eq]
  exact List.forall₂_map_left_iff.mpr hf

private theorem order_of_feasible {k : ℕ} {js : List Job} (hpos : ∀ x ∈ js, 1 ≤ x.1)
    (h : NoWaitFlowShopMeanFlowTimeFeasible (flowShop js k)) :
    ∃ o : List Job, o.Perm js ∧ cost 1 o + (js.map Prod.snd).sum ≤ k := by
  obtain ⟨l, rfl, hp, hl, hk⟩ := entries_of_feasible h
  let sorted := l.mergeSort fun x y => decide (x.1 ≤ y.1)
  have hperm : sorted.Perm l := List.mergeSort_perm _ _
  have hs : sorted.Pairwise fun x y => decide (x.1 ≤ y.1) :=
    List.pairwise_mergeSort (fun a b c h₁ h₂ => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) l
  have ha : sorted.Pairwise Apart := hp.perm hperm.symm fun h => h.symm
  have hc : sorted.Pairwise fun x y => x.1 + max x.2.2 y.2.1 ≤ y.1 :=
    (hs.and ha).imp fun h => h.2.2.1 (by
      have h₁ := h.1
      have h₂ := h.2.1
      simp only [decide_eq_true_eq] at h₁
      omega)
  have hlow : ∀ y ∈ sorted, 0 + max 1 y.2.1 ≤ y.1 := by
    intro y hy
    have h₁ := hpos y.2 (List.mem_map_of_mem (hperm.mem_iff.mp hy))
    have h₂ := hl y (hperm.mem_iff.mp hy)
    omega
  have key := cost_le_entries 0 1 sorted hlow hc
  refine ⟨sorted.map Prod.snd, hperm.map _, ?_⟩
  have e₁ := (hperm.map fun x : Entry => x.1 + x.2.2).sum_eq
  have e₂ := (hperm.map fun x : Entry => x.2.2).sum_eq
  have e₃ : ((l.map Prod.snd).map Prod.snd).sum = (l.map fun x : Entry => x.2.2).sum := by
    rw [List.map_map]; rfl
  have e₄ : (sorted.map fun x : Entry => x.1).sum = (sorted.map Prod.fst).sum := rfl
  rw [List.sum_map_add] at e₁
  rw [e₃]
  omega

private theorem feasible_of_order {k : ℕ} {js o : List Job} (hpos : ∀ x ∈ js, 1 ≤ x.1)
    (ho : o.Perm js) (hk : cost 1 o + (js.map Prod.snd).sum ≤ k) :
    NoWaitFlowShopMeanFlowTimeFeasible (flowShop js k) := by
  have hpos' : ∀ x ∈ o, 1 ≤ x.1 := fun x hx => hpos x (ho.mem_iff.mp hx)
  obtain ⟨l, hl, rfl⟩ := lift_perm (l := place 0 1 o) (js := js) (by rw [map_snd_place]; exact ho)
  have hlow := place_lower 0 1 o
  have hmem : ∀ x ∈ l, x.2 ∈ o := fun x hx => by
    rw [← map_snd_place 0 1 o]; exact List.mem_map_of_mem (hl.mem_iff.mp hx)
  refine feasible_of_entries (fun x hx => hpos' x.2 (hmem x hx))
    ((pairwise_place hpos').perm hl.symm fun h => h.symm) (fun x hx => ?_) ?_
  · have := hlow x (hl.mem_iff.mp hx); omega
  · have e₁ : (l.map fun x : Entry => x.1 + x.2.2).sum =
        ((place 0 1 o).map fun x : Entry => x.1 + x.2.2).sum := (hl.map _).sum_eq
    have e₂ : ((place 0 1 o).map fun x : Entry => x.2.2).sum = (o.map Prod.snd).sum := by
      conv_rhs => rw [← map_snd_place 0 1 o, List.map_map]
      rfl
    have e₃ := (ho.map Prod.snd).sum_eq
    rw [e₁, List.sum_map_add, sum_place, e₂]
    omega

/-! ### Hamiltonian paths -/

open Cslib.Complexity Cslib.Complexity.Karp

private theorem cost_trail {u v : ℕ} {l : List Job} (h : Trail u l v) : cost u l = load l := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨rfl, h⟩ := h
    simp [cost, load, ih h]

private theorem perm_range {n : ℕ} {p : List ℕ} (hd : p.Nodup) (hl : p.length = n)
    (hb : ∀ v ∈ p, v < n) : p.Perm (List.range n) :=
  (List.subperm_of_subset hd fun v hv => List.mem_range.mpr (hb v hv)).perm_of_length_le
    (by simp [hl])

private theorem getLast_of_stuck {R : ℕ → ℕ → Prop} {t : ℕ} {q : List ℕ} (ht : t ∈ q)
    (hc : q.IsChain R) (hs : ∀ v, ¬R t v) : q.getLast? = some t := by
  induction q with
  | nil => simp at ht
  | cons a q ih =>
    cases q with
    | nil => simp_all
    | cons b r =>
      obtain ⟨hab, hc⟩ := List.isChain_cons_cons.mp hc
      rw [List.getLast?_cons_cons]
      rcases List.mem_cons.mp ht with rfl | ht
      · exact absurd hab (hs b)
      · exact ih ht hc

private theorem ham_iff {s t n : ℕ} {es : List (ℕ × ℕ)} (hn : 0 < n) (ht : t < n)
    (hout : ∀ e ∈ es, e.1 ≠ t) :
    (∃ p, IsHamPath n es s t p) ↔
      NoWaitFlowShopMeanFlowTimeFeasible (flowShop (target s n es) (budget s n es)) := by
  have hpos : ∀ x ∈ target s n es, 1 ≤ x.1 := fun x hx =>
    (sound_jobs (hub_even _) (le_hub _) x hx).2.2.1
  constructor
  · rintro ⟨p, hnd, hlen, hlt, hhd, -, hch⟩
    obtain ⟨l, hl, htr, hk⟩ := order_of_path (perm_range hnd hlen hlt) hhd
      (hch.imp fun {_ _} h => h.1)
    exact feasible_of_order hpos hl (by rw [cost_trail htr]; exact hk)
  · intro h
    obtain ⟨o, ho, hk⟩ := order_of_feasible hpos h
    obtain ⟨q, hq, hhd, hch⟩ := path_of_order hn ho hk
    have hb : ∀ v ∈ q, v < n := fun v hv => List.mem_range.mp (hq.mem_iff.mp hv)
    refine ⟨q, hq.nodup_iff.mpr List.nodup_range, by simp [hq.length_eq], hb, hhd,
      getLast_of_stuck (hq.mem_iff.mpr (List.mem_range.mpr ht)) hch
        fun v hv => hout _ hv rfl,
      hch.imp_of_mem_imp fun u v hu hv h => ⟨h, hb u hu, hb v hv⟩⟩

private theorem reduceHam_shape (x : List Bool) : ∃ s t n es, reduceHam x = Path.encodeP s t n es ∧
    0 < n ∧ t < n ∧ ∀ e ∈ es, e.1 ≠ t := by
  unfold reduceHam
  split
  · rename_i φ _
    refine ⟨_, _, _, _, show toHam φ = _ from rfl, Nat.succ_pos _, Nat.lt_succ_self _, ?_⟩
    rintro ⟨u, v⟩ he
    obtain ⟨i, hi, hc⟩ := hamEdges_cases he
    have hk := hpT_add_le (m := φ.length) hi
    have hm := le_hpT φ.length i
    simp only [hpR] at hc
    dsimp only
    rcases hc with ⟨rfl, -⟩ | ⟨rfl | rfl, -⟩ | ⟨l, hl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ |
      ⟨j, hj, ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩⟩ <;> omega
  · exact ⟨0, 0, 2, [], rfl, by decide, by decide, by simp⟩

/-! ### Reading the unary path encoding -/

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.StreamScan

private abbrev Bits := List Bool

/-- The start vertex and the vertex count in unary, and the arcs with unary ends. -/
private abbrev Parsed := Bits × Bits × List (Bits × Bits)

private def unary (m : ℕ) : Bits := List.replicate m true

private def parsed (s n : ℕ) (es : List (ℕ × ℕ)) : Parsed :=
  (unary s, unary n, es.map fun e => (unary e.1, unary e.2))

private def pairUp (w : Bits) : Bits := w.flatMap fun b => [true, b]

private theorem delimit_append (w x : Bits) : delimit (w ++ x) = pairUp w ++ delimit x := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [delimit, pairUp, ih]

private theorem delimit_blocks (m : ℕ) (w x : Bits) :
    delimit ((List.replicate m w).flatten ++ x) =
      (List.replicate m (pairUp w)).flatten ++ delimit x := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, delimit_append, ih]

private theorem encode_unary (m : ℕ) :
    bitEncode (unary m) = (List.replicate m [true, true, false]).flatten := by
  simp [unary, PolyRaw.encode_list, List.map_replicate]
  rfl

private inductive Phase | source | target | count | tail | head
  deriving DecidableEq

private instance instFintypePhase : Fintype Phase :=
  ⟨{.source, .target, .count, .tail, .head}, fun x => by cases x <;> simp⟩

private def readStep : Phase → Bool → Phase × Bits
  | .source, true => (.source, pairUp [true, true, false])
  | .source, false => (.target, [false])
  | .target, true => (.target, [])
  | .target, false => (.count, [])
  | .count, true => (.count, pairUp [true, true, false])
  | .count, false => (.tail, [false])
  | .tail, true => (.tail, pairUp (pairUp [true, true, false]))
  | .tail, false => (.head, pairUp [false])
  | .head, true => (.head, pairUp [true, true, false])
  | .head, false => (.tail, [false])

private def readPath : Bits → Bits := scan readStep (fun _ => []) .source

private theorem scan_unary (q q' : Phase) (h₁ : (readStep q true).1 = q)
    (h₀ : (readStep q false).1 = q') (m : ℕ) (r : Bits) :
    scan readStep (fun _ => []) q (List.replicate m true ++ false :: r) =
      (List.replicate m (readStep q true).2).flatten ++
        ((readStep q false).2 ++ scan readStep (fun _ => []) q' r) := by
  induction m with
  | zero => simp [scan, h₀]
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, scan, h₁, ih, List.replicate_succ, List.flatten_cons,
      List.append_assoc]

private theorem delimit_unary (m : ℕ) :
    delimit (bitEncode (unary m)) =
      (List.replicate m (pairUp [true, true, false])).flatten ++ [false] := by
  have := delimit_blocks m [true, true, false] []
  rwa [List.append_nil, ← encode_unary] at this

private theorem delimit_arc (u v : ℕ) :
    delimit (bitEncode (unary u, unary v)) =
      (List.replicate u (pairUp (pairUp [true, true, false]))).flatten ++
        (pairUp [false] ++
          ((List.replicate v (pairUp [true, true, false])).flatten ++ [false])) := by
  rw [PolyRaw.encode_pair, delimit_unary, List.append_assoc, delimit_blocks, delimit_append,
    delimit_unary]

private theorem scan_arcs (es : List (ℕ × ℕ)) :
    scan readStep (fun _ => []) .tail (Karp.edgeBits es) =
      bitEncode (es.map fun e => (unary e.1, unary e.2)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : Karp.edgeBits (e :: es) = List.replicate e.1 true ++ false ::
        (List.replicate e.2 true ++ false :: Karp.edgeBits es) := by
      simp [Karp.edgeBits]
    rw [he, scan_unary .tail .head rfl rfl, scan_unary .head .tail rfl rfl, List.map_cons,
      PolyRaw.encode_cons, delimit_arc]
    simp only [readStep, ih, List.append_assoc, List.cons_append, List.nil_append]

private theorem readPath_encodeP (s t n : ℕ) (es : List (ℕ × ℕ)) :
    readPath (Path.encodeP s t n es) = bitEncode (parsed s n es) := by
  rw [readPath, Path.encodeP, Karp.encodeE_eq, scan_unary .source .target rfl rfl,
    scan_unary .target .count rfl rfl, scan_unary .count .tail rfl rfl, parsed,
    PolyRaw.encode_pair, PolyRaw.encode_pair, delimit_unary, delimit_unary]
  simp only [readStep, scan_arcs, List.append_assoc, List.cons_append, List.nil_append,
    List.flatten_replicate_nil]

/-! ### Writing the scheduling instance -/

private def start (p : Parsed) : ℕ := p.1.length
private def count (p : Parsed) : ℕ := p.2.1.length
private def arcs (p : Parsed) : List (ℕ × ℕ) := p.2.2.map fun e => (e.1.length, e.2.length)

private def build (p : Parsed) : NoWaitFlowShopSchedulingInstance :=
  flowShop (target (start p) (count p) (arcs p)) (budget (start p) (count p) (arcs p))

private theorem build_parsed (s n : ℕ) (es : List (ℕ × ℕ)) :
    build (parsed s n es) = flowShop (target s n es) (budget s n es) := by
  have h : arcs (parsed s n es) = es := by simp [arcs, parsed, unary, Function.comp_def]
  have hs : start (parsed s n es) = s := by simp [start, parsed, unary]
  have hn : count (parsed s n es) = n := by simp [count, parsed, unary]
  rw [build, h, hs, hn]

/-- A unary word whose length is `bulk`. -/
private def bulkWord (p : Parsed) : Bits :=
  p.1 ++ p.1 ++ unary 7 ++ p.2.1.flatMap (fun _ => p.2.1 ++ p.2.1) ++
    p.2.1.flatMap (fun _ => unary 16) ++ p.2.2.flatMap fun e => e.1 ++ e.1 ++ e.2 ++ e.2 ++ unary 11

private theorem sum_vertices (n : ℕ) :
    ((List.range n).map fun i => 4 * i + 18).sum = 2 * n * n + 16 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    ring

private theorem length_bulkWord (p : Parsed) :
    (bulkWord p).length = bulk (start p) (count p) (arcs p) := by
  simp only [bulkWord, bulk, start, count, arcs, unary, sum_vertices, List.length_append,
    List.length_flatMap, List.length_replicate, List.map_const', List.sum_replicate, smul_eq_mul,
    List.map_map, Function.comp_def]
  ring_nf

private def word1 (p : Parsed) : Bits := bulkWord p ++ [true]
private def word2 (p : Parsed) : Bits := (word1 p).flatMap fun _ => word1 p
private def word3 (p : Parsed) : Bits := (word1 p).flatMap fun _ => word2 p
private def hubOf (p : Parsed) : ℕ := hub (bulkWord p).length

private def padJobs (p : Parsed) : List (List ℕ) :=
  (word3 p ++ word3 p ++ [true]).flatMap fun _ => (word2 p).map fun _ => [hubOf p, hubOf p]

private def jobsOut (p : Parsed) : List (List ℕ) :=
  [[1, entry (start p)], [entry (start p), hubOf p]] ++
    (List.range (count p)).flatMap (fun i =>
      [[3, entry i], [entry i, exitV i], [exitV i, 4], [hubOf p, 3], [4, hubOf p]]) ++
    p.2.2.flatMap (fun e => [[exitV e.1.length, entry e.2.length],
      [hubOf p, exitV e.1.length], [entry e.2.length, hubOf p]]) ++
    padJobs p

private theorem padJobs_eq (p : Parsed) :
    padJobs p = List.replicate (pad (bulkWord p).length) [hubOf p, hubOf p] := by
  rw [List.eq_replicate_iff]
  constructor
  · simp only [padJobs, word3, word2, word1, pad, hub, List.length_flatMap,
      List.length_append, List.length_singleton, List.map_const', List.sum_replicate, smul_eq_mul,
      List.length_replicate]
    ring
  · intro x hx
    simp only [padJobs, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨-, -, -, -, rfl⟩ := hx
    rfl

private theorem jobsOut_eq (p : Parsed) :
    jobsOut p = (target (start p) (count p) (arcs p)).map fun x => [x.1, x.2] := by
  simp only [jobsOut, target, jobs, padJobs_eq, length_bulkWord, hubOf, arcs, List.map_append,
    List.map_flatMap, List.flatMap_map, List.map_replicate, vertexJobs, arcJobs, List.map_cons,
    List.map_nil]

private theorem tri_eq (x : ℕ) : tri x = x * (x + 1) / 2 := by
  have h : 2 * tri x = x * (x + 1) := by
    induction x with
    | zero => rfl
    | succ x ih => rw [tri, Nat.mul_add, ih]; ring
  omega

section Raw

variable {α : Type} [BitstringEncoding α]

private theorem rawAdd {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a + g a :=
  (hf.pair hg).comp BinaryNatArith.natAdd_raw

private theorem rawMul {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a * g a :=
  (hf.pair hg).comp BinaryNatArith.natMul_raw

private theorem rawDiv {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a / g a :=
  (hf.pair hg).comp BinaryNatArith.natDiv_raw

private theorem rawJob {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => [f a, g a] :=
  hf.cons hg.singleton

private theorem rawHub {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => hub (f a) :=
  rawMul (rawMul (.const 2) (rawAdd hf (.const 1)))
    (rawMul (rawAdd hf (.const 1)) (rawAdd hf (.const 1)))

private theorem rawPad {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => pad (f a) :=
  rawMul (rawAdd (rawHub hf) (.const 1)) (rawMul (rawAdd hf (.const 1)) (rawAdd hf (.const 1)))

private theorem rawEntry {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => entry (f a) :=
  rawAdd (rawMul (.const 2) hf) (.const 6)

private theorem rawExit {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => exitV (f a) :=
  rawAdd (rawMul (.const 2) hf) (.const 5)

private theorem rawTri {f : α → ℕ} (hf : PolyRaw f) : PolyRaw fun a => tri (f a) :=
  (rawDiv (rawMul hf (rawAdd hf (.const 1))) (.const 2)).congr fun _ => (tri_eq _).symm

private theorem rawBound {b r c : α → ℕ} (hb : PolyRaw b) (hr : PolyRaw r) (hc : PolyRaw c) :
    PolyRaw fun a => bound (b a) (r a) (c a) :=
  rawAdd (rawMul (rawHub hb) (rawAdd (rawTri (rawAdd (rawAdd hr (rawPad hb)) (.const 1)))
    (rawMul hr (rawAdd hr (.const 1)))))
    (rawMul (rawAdd (rawAdd (rawAdd hr (rawPad hb)) hc) (.const 1)) hb)

end Raw

private theorem polyS : PolyRaw (fun p : Parsed => p.1) := PolyRaw.fst
private theorem polyN : PolyRaw (fun p : Parsed => p.2.1) := PolyRaw.snd.comp PolyRaw.fst
private theorem polyE : PolyRaw (fun p : Parsed => p.2.2) := PolyRaw.snd.comp PolyRaw.snd

private theorem polyBulkWord : PolyRaw bulkWord := by
  have h₁ : PolyRaw (fun p : Parsed => p.2.1.flatMap fun _ => p.2.1 ++ p.2.1) :=
    PolyRaw.listFlatMap (h := fun p : Parsed => p.2.1) (f := fun p _ => p.2.1 ++ p.2.1) polyN
      (PolyRaw.fst.comp (polyN.append polyN))
  have h₂ : PolyRaw (fun p : Parsed => p.2.1.flatMap fun _ => unary 16) :=
    PolyRaw.listFlatMap (h := fun p : Parsed => p.2.1) (f := fun _ _ => unary 16) polyN
      (.const _)
  have hU : PolyRaw (fun q : Parsed × (Bits × Bits) => q.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hV : PolyRaw (fun q : Parsed × (Bits × Bits) => q.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have h₃ : PolyRaw (fun p : Parsed =>
      p.2.2.flatMap fun e => e.1 ++ e.1 ++ e.2 ++ e.2 ++ unary 11) :=
    PolyRaw.listFlatMap (h := fun p : Parsed => p.2.2)
      (f := fun _ e => e.1 ++ e.1 ++ e.2 ++ e.2 ++ unary 11) polyE
      ((((hU.append hU).append hV).append hV).append (.const _))
  exact ((((polyS.append polyS).append (.const _)).append h₁).append h₂).append h₃

private theorem polyBulk : PolyRaw (fun p => (bulkWord p).length) :=
  polyBulkWord.comp PolyRaw.length

private theorem polyHubOf : PolyRaw hubOf := rawHub polyBulk

private theorem polyWord1 : PolyRaw word1 := polyBulkWord.append (.const _)

private theorem polyWord2 : PolyRaw word2 :=
  PolyRaw.listFlatMap (h := word1) (f := fun p _ => word1 p) polyWord1 (PolyRaw.fst.comp polyWord1)

private theorem polyWord3 : PolyRaw word3 :=
  PolyRaw.listFlatMap (h := word1) (f := fun p _ => word2 p) polyWord1 (PolyRaw.fst.comp polyWord2)

private theorem polyPadJobs : PolyRaw padJobs :=
  PolyRaw.listFlatMap (h := fun p => word3 p ++ word3 p ++ [true])
    (f := fun p _ => (word2 p).map fun _ => [hubOf p, hubOf p])
    ((polyWord3.append polyWord3).append (.const _))
    (PolyRaw.fst.comp (PolyRaw.listMap (h := word2) (f := fun p _ => [hubOf p, hubOf p]) polyWord2
      (PolyRaw.fst.comp (rawJob polyHubOf polyHubOf))))

private theorem polyStart : PolyRaw start := polyS.comp PolyRaw.length

private theorem polyCount : PolyRaw count := polyN.comp PolyRaw.length

private theorem polyHead : PolyRaw (fun p => [[1, entry (start p)], [entry (start p), hubOf p]]) :=
  (rawJob (.const 1) (rawEntry polyStart)).cons (rawJob (rawEntry polyStart) polyHubOf).singleton

private theorem polyVertices : PolyRaw (fun p => (List.range (count p)).flatMap fun i =>
    [[3, entry i], [entry i, exitV i], [exitV i, 4], [hubOf p, 3], [4, hubOf p]]) := by
  have hi : PolyRaw (fun q : Parsed × ℕ => q.2) := PolyRaw.snd
  have hh : PolyRaw (fun q : Parsed × ℕ => hubOf q.1) := PolyRaw.fst.comp polyHubOf
  have hf : PolyRaw (fun q : Parsed × ℕ =>
      [[3, entry q.2], [entry q.2, exitV q.2], [exitV q.2, 4], [hubOf q.1, 3], [4, hubOf q.1]]) :=
    (rawJob (.const 3) (rawEntry hi)).cons ((rawJob (rawEntry hi) (rawExit hi)).cons
      ((rawJob (rawExit hi) (.const 4)).cons ((rawJob hh (.const 3)).cons
        (rawJob (.const 4) hh).singleton)))
  exact PolyRaw.listFlatMap (h := fun p => List.range (count p)) (f := fun p i =>
      [[3, entry i], [entry i, exitV i], [exitV i, 4], [hubOf p, 3], [4, hubOf p]])
    (polyN.comp PolyRaw.rangeLength) hf

private theorem polyArcs : PolyRaw (fun p : Parsed => p.2.2.flatMap fun e =>
    [[exitV e.1.length, entry e.2.length], [hubOf p, exitV e.1.length],
      [entry e.2.length, hubOf p]]) := by
  have hu : PolyRaw (fun q : Parsed × (Bits × Bits) => q.2.1.length) :=
    (PolyRaw.snd.comp PolyRaw.fst).comp PolyRaw.length
  have hv : PolyRaw (fun q : Parsed × (Bits × Bits) => q.2.2.length) :=
    (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.length
  have hh : PolyRaw (fun q : Parsed × (Bits × Bits) => hubOf q.1) := PolyRaw.fst.comp polyHubOf
  have hf : PolyRaw (fun q : Parsed × (Bits × Bits) =>
      [[exitV q.2.1.length, entry q.2.2.length], [hubOf q.1, exitV q.2.1.length],
        [entry q.2.2.length, hubOf q.1]]) :=
    (rawJob (rawExit hu) (rawEntry hv)).cons ((rawJob hh (rawExit hu)).cons
      (rawJob (rawEntry hv) hh).singleton)
  exact PolyRaw.listFlatMap (h := fun p : Parsed => p.2.2) (f := fun p e =>
      [[exitV e.1.length, entry e.2.length], [hubOf p, exitV e.1.length],
        [entry e.2.length, hubOf p]]) polyE hf

private theorem polyJobsOut : PolyRaw jobsOut :=
  ((polyHead.append polyVertices).append polyArcs).append polyPadJobs

private theorem polyBudget : PolyRaw (fun p => budget (start p) (count p) (arcs p)) := by
  have hm : PolyRaw (fun p : Parsed => p.2.2.length) := polyE.comp PolyRaw.length
  refine (rawBound polyBulk (rawAdd polyCount hm) (rawMul (.const 2) (rawAdd (rawAdd (.const 1)
    (rawMul (.const 2) polyCount)) hm))).congr fun p => ?_
  simp only [budget, length_bulkWord, arcs, List.length_map]

private theorem polyBuild : PolyRaw build :=
  ((PolyRaw.const 2).pair (polyJobsOut.pair polyBudget)).congr fun p => by
    simp only [build, flowShop, jobsOut_eq]

/-! ### The reduction -/

private theorem wellFormed_flowShop (s n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (flowShop (target s n es) (budget s n es)) := by
  refine ⟨⟨Nat.two_pos, fun job hj => ?_, ?_⟩, rfl⟩
  · simp only [List.mem_map] at hj
    obtain ⟨x, -, rfl⟩ := hj
    rfl
  · change 0 < budget s n es
    unfold budget bound
    generalize bulk s n es = b
    have h₁ : 0 < hub b := by unfold hub; positivity
    have h₂ : 0 < tri (n + es.length + pad b + 1) := by rw [tri]; omega
    have h₃ := Nat.mul_le_mul_left (hub b)
      (Nat.le_add_right (tri (n + es.length + pad b + 1)) ((n + es.length) * (n + es.length + 1)))
    have h₄ := Nat.mul_pos h₁ h₂
    omega

private theorem dec_flowShop (s n : ℕ) (es : List (ℕ × ℕ)) :
    twoProcessorNoWaitFlowShopMeanFlowTimeDec
        (bitEncode (flowShop (target s n es) (budget s n es))) = true ↔
      NoWaitFlowShopMeanFlowTimeFeasible (flowShop (target s n es) (budget s n es)) := by
  rw [twoProcessorNoWaitFlowShopMeanFlowTimeDec, bitDecode_bitEncode]
  simp only [decide_eq_true_eq, wellFormed_flowShop, true_and]

/-- **SAT reduces to TWO-PROCESSOR NO-WAIT FLOW-SHOP MEAN FLOW TIME.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS16], comment (open for fixed
`m ≥ 2`); Röck (1984). -/
public theorem satDec_polyManyOneRed_twoProcessorNoWaitFlowShopMeanFlowTime :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec twoProcessorNoWaitFlowShopMeanFlowTimeDec := by
  obtain ⟨F, hF, hbuild⟩ := polyBuild
  have hr : IsPolyTime readPath := polyScan _ _ _
  refine ⟨F ∘ readPath ∘ reduceHam, (isPolyTime_reduceHam.comp hr).comp hF, fun x => ?_⟩
  obtain ⟨s, t, n, es, hx, hn, ht, hout⟩ := reduceHam_shape x
  rw [satDec_eq_hamPathDec_reduceHam, Function.comp_apply, Function.comp_apply, hx,
    readPath_encodeP, hbuild, build_parsed, Bool.eq_iff_iff, hamPathDec_encodeP, dec_flowShop,
    ham_iff hn ht hout]

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorNoWaitFlowShopMeanFlowTime
