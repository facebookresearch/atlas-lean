/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.BallSortPuzzleDefs
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.List.Count
import Mathlib.Data.List.Induction
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-!
# Short solutions of the ball sort puzzle

Ignore the order of the bins. Strip from each bin all balls that can be removed without
exposing a different color. The remaining prefix is its core. Each move either shortens a
core or leaves all cores unchanged. Between changes of core, match the bins at the two
ends of the stretch by core and move balls directly from surpluses to deficits. If a
wrong-colored bin blocks a transfer, it is monochromatic and we can try to move its own
balls instead. Two consecutive blockages let us improve the matching without moving a ball.
-/

namespace MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle

private abbrev Bin := List ℕ
private abbrev Board := List Bin
private abbrev Bins := Multiset Bin

private abbrev Accepts (b : Bin) (c : ℕ) := b = [] ∨ b.getLast? = some c

private def core : Bin → Bin :=
  List.reverseRec (motive := fun _ => Bin) [] fun b c k => if Accepts b c then k else b ++ [c]

private theorem core_push (b : Bin) (c : ℕ) :
    core (b ++ [c]) = if Accepts b c then core b else b ++ [c] := by
  simp only [core, List.reverseRec_concat]

private theorem accepts_more {b : Bin} {c : ℕ} (h : Accepts b c) (n : ℕ) :
    Accepts (b ++ List.replicate n c) c := by
  cases n with
  | zero => simpa using h
  | succ n => exact .inr (by rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat])

private theorem view (b : Bin) :
    ∃ c n, Accepts (core b) c ∧ b = core b ++ List.replicate n c := by
  induction b using List.reverseRecOn with
  | nil => exact ⟨0, 0, .inl (by simp [core]), by simp [core]⟩
  | append_singleton b c ih =>
    rw [core_push]
    split
    next h =>
      obtain ⟨d, n, hd, he⟩ := ih
      have hc : Accepts (core b) c ∧ b = core b ++ List.replicate n c := by
        by_cases hb : b = []
        · subst b
          have := congrArg List.length he
          simp [core] at this
          simp [core, this, Accepts]
        have ht := h.resolve_left hb
        have : d = c := by
          have hp := (accepts_more hd n).resolve_left (he ▸ hb)
          rw [← he, ht] at hp
          exact (Option.some.inj hp).symm
        exact this ▸ ⟨hd, he⟩
      refine ⟨c, n + 1, hc.1, ?_⟩
      rw [List.replicate_succ', ← List.append_assoc, ← hc.2]
    next => exact ⟨c, 0, .inr List.getLast?_concat, by simp⟩

-- Equal cores mean a common prefix followed by copies of the same color, unless
-- both bins are monochromatic (possibly empty).
private theorem shapes {a b : Bin} (hk : core a = core b) :
    ∃ k c d m n, a = k ++ List.replicate m c ∧ b = k ++ List.replicate n d ∧
      Accepts k c ∧ Accepts k d ∧ (c = d ∨ k = []) := by
  obtain ⟨c, m, hc, ha⟩ := view a
  obtain ⟨d, n, hd, hb⟩ := view b
  rw [← hk] at hd hb
  refine ⟨_, _, _, _, _, ha, hb, hc, hd, or_iff_not_imp_right.mpr fun h => ?_⟩
  exact Option.some.inj ((hc.resolve_left h).symm.trans (hd.resolve_left h))

private theorem bin_eq {a b : Bin} (hk : core a = core b)
    (he : ∀ c, a.count c = b.count c) : a = b := by
  obtain ⟨k, c, d, m, n, rfl, rfl, _, _, _⟩ := shapes hk
  have h := he c
  by_cases hcd : c = d
  · subst d
    simp only [List.count_append, List.count_replicate_self, Nat.add_left_cancel_iff] at h
    rw [h]
  · have h' := he d
    simp [List.count_replicate, hcd, Ne.symm hcd] at h h'
    simp [h, h']

private def cost (a b : Bin) : ℕ :=
  if a.getLast? = b.getLast? then a.length - b.length else a.length

private theorem cost_le (a b : Bin) : cost a b ≤ a.length := by
  unfold cost
  split <;> omega

private theorem cost_same {b : Bin} {c : ℕ} (h : Accepts b c) (m n : ℕ) :
    cost (b ++ List.replicate m c) (b ++ List.replicate n c) = m - n := by
  have hm := accepts_more h m
  have hn := accepts_more h n
  unfold cost
  split
  · simp; omega
  next hne =>
    rcases hm with hm | hm
    · have := congrArg List.length hm
      simp at this
      simp [this]
    rcases hn with hn | hn
    · have := congrArg List.length hn
      simp at this
      simp [this]
    exact (hne (hm.trans hn.symm)).elim

private theorem cost_other {c d : ℕ} (hd : d ≠ c) (m n : ℕ) :
    cost (List.replicate m d) (List.replicate (n + 1) c) = m := by
  cases m with
  | zero => simp [cost]
  | succ m => simp only [cost, List.replicate_succ', List.getLast?_concat, Option.some.injEq,
      ite_eq_right hd, List.length_append, List.length_replicate, List.length_singleton]

private def Blocked (a b : Bin) (c : ℕ) : Prop :=
  ∃ d m n, d ≠ c ∧ a = List.replicate (m + 1) d ∧ b = List.replicate (n + 1) c

private theorem surplus {a b : Bin} {c : ℕ} (hk : core a = core b) (hc : b.count c < a.count c) :
    (∃ r, a = r ++ [c] ∧ Accepts r c ∧ cost a b = cost r b + 1) ∧
    ((Accepts b c ∧ b.length < a.length ∧ cost (b ++ [c]) a ≤ cost b a) ∨ Blocked b a c) := by
  obtain ⟨k, d, e, m, n, rfl, rfl, hd, he, hde⟩ := shapes hk
  simp only [List.count_append, List.count_replicate, beq_iff_eq, Nat.add_lt_add_iff_left] at hc
  split at hc <;> split at hc <;> try omega
  all_goals subst d
  · subst e
    obtain _ | m := m
    · omega
    refine ⟨⟨k ++ List.replicate m c, by rw [List.replicate_succ', List.append_assoc],
      accepts_more hd m, by rw [cost_same hd, cost_same hd]; omega⟩,
      .inl ⟨accepts_more hd n, by simp; omega, ?_⟩⟩
    rw [List.append_assoc, ← List.replicate_succ', cost_same hd, cost_same hd]
    omega
  · have hne : c ≠ e := by grind
    obtain rfl := hde.resolve_left hne
    obtain _ | m := m
    · omega
    simp only [List.nil_append]
    have ha : Accepts (List.replicate m c) c := by
      simpa using accepts_more (b := []) (c := c) (.inl rfl) m
    refine ⟨⟨List.replicate m c, List.replicate_succ', ha, ?_⟩, ?_⟩
    · cases n with
      | zero => simp [cost]
      | succ n => rw [cost_other hne, cost_other hne]
    · cases n with
      | zero =>
        refine .inl ⟨.inl rfl, by simp, ?_⟩
        simp [cost, List.replicate_succ']
      | succ n => exact .inr ⟨e, n, m, hne.symm, rfl, rfl⟩

/-! ### Matching the two ends of a stretch with unchanged cores -/

private def balls (s : Bins) : Multiset ℕ := s.bind fun a => ↑a

private def Fits (h : ℕ) (s : Bins) : Prop := ∀ b ∈ s, b.length ≤ h

private inductive Step (h : ℕ) : Bins → Bins → Prop
  | move (a b : Bin) (c : ℕ) (r : Bins) (hb : Accepts b c) (hl : b.length < h) :
      Step h ((a ++ [c]) ::ₘ b ::ₘ r) (a ::ₘ (b ++ [c]) ::ₘ r)

private inductive Walk (h : ℕ) : ℕ → Bins → Bins → Prop
  | nil {s} : Walk h 0 s s
  | cons {s u t n} (move : Step h s u) (rest : Walk h n u t) : Walk h (n + 1) s t

variable {h n : ℕ} {s u t : Bins}

private theorem Step.balls_eq (hs : Step h s t) : balls s = balls t := by
  cases hs with
  | move a b c r => simp [balls, ← Multiset.coe_add, add_assoc, add_comm, add_left_comm]

private theorem Step.fits (hs : Step h s t) (hf : Fits h s) : Fits h t := by
  cases hs with
  | move a b c r hb hl =>
    simp only [Fits, Multiset.mem_cons, forall_eq_or_imp, List.length_append,
      List.length_singleton] at hf ⊢
    exact ⟨by omega, hl, hf.2.2⟩

private theorem Walk.trans {m : ℕ} (hw : Walk h n s u) (hv : Walk h m u t) :
    Walk h (n + m) s t := by
  induction hw with
  | nil => simpa using hv
  | cons hs _ ih => rw [Nat.succ_add]; exact .cons hs (ih hv)

private theorem Walk.balls_eq (hw : Walk h n s t) : balls s = balls t := by
  induction hw with
  | nil => rfl
  | cons hs _ ih => exact hs.balls_eq.trans ih

private abbrev Pairs := Multiset (Bin × Bin)
private abbrev left (p : Pairs) := p.map Prod.fst
private abbrev right (p : Pairs) := p.map Prod.snd
private def score (p : Pairs) := (p.map fun z => cost z.1 z.2).sum
private def Matched (p : Pairs) : Prop := ∀ z ∈ p, core z.1 = core z.2

private theorem pair_up (he : s.map core = t.map core) :
    ∃ p, Matched p ∧ left p = s ∧ right p = t := by
  induction s using Multiset.induction_on generalizing t with
  | empty =>
    have : t = 0 := Multiset.map_eq_zero.mp he.symm
    exact ⟨0, by simp [Matched], rfl, this.symm⟩
  | cons a s ih =>
    have ha : core a ∈ t.map core := he ▸ Multiset.mem_map_of_mem _ (Multiset.mem_cons_self a s)
    obtain ⟨b, hb, hk⟩ := Multiset.mem_map.mp ha
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hb
    rw [Multiset.map_cons, Multiset.map_cons, hk, Multiset.cons_inj_right] at he
    obtain ⟨p, hp, rfl, rfl⟩ := ih he
    refine ⟨(a, b) ::ₘ p, ?_, Multiset.map_cons _ _ _, Multiset.map_cons _ _ _⟩
    simp only [Matched, Multiset.mem_cons, forall_eq_or_imp]
    exact ⟨hk.symm, hp⟩

private theorem score_le (p : Pairs) : score p ≤ (balls (left p)).card := by
  induction p using Multiset.induction_on with
  | empty => simp [score]
  | cons z p ih =>
    simp only [score, left, balls, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind,
      Multiset.card_add, Multiset.coe_card] at ih ⊢
    exact Nat.add_le_add (cost_le _ _) ih

variable {p : Pairs}

private theorem counts_le (c : ℕ) (hle : ∀ z ∈ p, z.1.count c ≤ z.2.count c) :
    (balls (left p)).count c ≤ (balls (right p)).count c := by
  induction p using Multiset.induction_on with
  | empty => exact le_rfl
  | cons z p ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at hle
    simp only [left, right, balls, Multiset.map_cons, Multiset.cons_bind, Multiset.count_add,
      Multiset.coe_count]
    exact Nat.add_le_add hle.1 (ih hle.2)

private theorem find_donor (he : balls (left p) = balls (right p))
    (hm : Matched p) (hne : left p ≠ right p) : ∃ z ∈ p, ∃ c, z.2.count c < z.1.count c := by
  by_contra! hle
  apply hne
  refine Multiset.map_congr rfl fun z hz => bin_eq (hm z hz) fun c => ?_
  refine le_antisymm (hle z hz c) ?_
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hz
  have hq := counts_le (p := q) c fun w hw => hle w (Multiset.mem_cons_of_mem hw) c
  have hh := congrArg (Multiset.count c) he
  simp only [left, right, balls, Multiset.map_cons, Multiset.cons_bind, Multiset.count_add,
    Multiset.coe_count] at hh hq
  omega

private def Progress (h : ℕ) (p : Pairs) : Prop :=
  ∃ q, Matched q ∧ right q = right p ∧ score q < score p ∧
    (left q = left p ∨ Step h (left p) (left q))

-- Try a transfer from a given donor. If it fails, exhibit a new donor that is
-- blocked on the receiving end for the original color.
private theorem try_move {a b : Bin} {c : ℕ} (hm : Matched ((a, b) ::ₘ p))
    (he : balls (left ((a, b) ::ₘ p)) = balls (right ((a, b) ::ₘ p)))
    (hf : Fits h (right ((a, b) ::ₘ p))) (hc : b.count c < a.count c) :
    Progress h ((a, b) ::ₘ p) ∨
      ∃ x y r, p = (x, y) ::ₘ r ∧ Blocked x y c := by
  have hd : ∃ z ∈ p, z.1.count c < z.2.count c := by
    by_contra! hle
    have hle' : (balls (right p)).count c ≤ (balls (left p)).count c := by
      have hh := counts_le (p := p.map Prod.swap) c (by
        intro z hz
        obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hz
        exact hle w hw)
      simpa [left, right, Multiset.map_map, Function.comp_def] using hh
    have hh := congrArg (Multiset.count c) he
    simp only [left, right, balls, Multiset.map_cons, Multiset.cons_bind, Multiset.count_add,
      Multiset.coe_count] at hh hle'
    omega
  obtain ⟨⟨x, y⟩, hz, hz'⟩ := hd
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hz
  simp only [Matched, Multiset.mem_cons, forall_eq_or_imp] at hm
  obtain ⟨r, rfl, hr, hcost⟩ := (surplus hm.1 hc).1
  rcases (surplus hm.2.1.symm hz').2 with ⟨hx, hxy, hcost'⟩ | hbad
  · have hy := hf y (by simp [right])
    refine .inl ⟨(r, b) ::ₘ (x ++ [c], y) ::ₘ q, ?_, by simp [right], ?_, .inr ?_⟩
    · simp only [core_push, ite_eq_left hr] at hm
      simp only [Matched, Multiset.mem_cons, forall_eq_or_imp, core_push, ite_eq_left hx]
      exact hm
    · simp only [score, Multiset.map_cons, Multiset.sum_cons, hcost]
      omega
    · simp only [left, Multiset.map_cons]
      exact .move r x c _ hx (hxy.trans_le hy)
  · exact .inr ⟨x, y, q, rfl, hbad⟩

private theorem core_mono (n c : ℕ) : core (List.replicate n c) = [] := by
  induction n with
  | zero => simp [core]
  | succ n ih =>
    have ha : Accepts (List.replicate n c) c := by
      simpa using accepts_more (b := []) (c := c) (.inl rfl) n
    rw [List.replicate_succ', core_push, ite_eq_left ha, ih]

private theorem progress (he : balls (left p) = balls (right p)) (hm : Matched p)
    (hf : Fits h (right p)) (hne : left p ≠ right p) : Progress h p := by
  obtain ⟨⟨a, b⟩, hz, c, hc⟩ := find_donor he hm hne
  obtain ⟨p, rfl⟩ := Multiset.exists_cons_of_mem hz
  rcases try_move hm he hf hc with done | ⟨x, y, q, rfl, d, m, n, hdc, rfl, rfl⟩
  · exact done
  rw [Multiset.cons_swap] at he hm hf ⊢
  have hd : (List.replicate (n + 1) c).count d < (List.replicate (m + 1) d).count d := by
    simp [List.count_replicate, hdc.symm]
  rcases try_move hm he hf hd with done | ⟨x, y, r, hr, e, i, j, hed, rfl, rfl⟩
  · exact done
  rw [hr] at hm ⊢
  refine ⟨(List.replicate (m + 1) d, List.replicate (j + 1) d) ::ₘ
    (List.replicate (i + 1) e, List.replicate (n + 1) c) ::ₘ r, ?_,
    ?_, ?_, .inl (by simp [left])⟩
  · simpa [Matched, core_mono] using hm
  · simp only [right, Multiset.map_cons]
    exact Multiset.cons_swap _ _ _
  · have h₁ := cost_le (List.replicate (i + 1) e) (List.replicate (n + 1) c)
    have h₂ := cost_same (b := []) (c := d) (.inl rfl) (m + 1) (j + 1)
    simp only [List.length_replicate, List.nil_append] at h₁ h₂
    simp only [score, Multiset.map_cons, Multiset.sum_cons, h₂, cost_other hdc, cost_other hed]
    omega

private theorem redistribute {p : Pairs} (he : balls (left p) = balls (right p)) (hm : Matched p)
    (hf : Fits h (right p)) : ∃ n ≤ score p, Walk h n (left p) (right p) := by
  by_cases hh : left p = right p
  · exact ⟨0, Nat.zero_le _, hh ▸ .nil⟩
  obtain ⟨q, hq, hr, hs, hstep⟩ := progress he hm hf hh
  have hb : balls (left q) = balls (right q) := by
    rw [hr, ← he]
    exact hstep.elim (congrArg balls) (fun hx => hx.balls_eq.symm)
  obtain ⟨n, hn, hw⟩ := redistribute hb hq (by rw [hr]; exact hf)
  rw [hr] at hw
  rcases hstep with heq | hm'
  · exact ⟨n, by omega, heq ▸ hw⟩
  · exact ⟨n + 1, by omega, .cons hm' hw⟩
termination_by score p

/-! ### Compression and removal of unused empty bins -/

private def rank (s : Bins) := ((s.map core).map List.length).sum

private theorem rank_le (s : Bins) : rank s ≤ (balls s).card := by
  induction s using Multiset.induction_on with
  | empty => simp [rank]
  | cons b s ih =>
    obtain ⟨_, _, _, he⟩ := view b
    have hh := congrArg List.length he
    simp only [List.length_append] at hh
    simp only [rank, balls, Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind,
      Multiset.card_add, Multiset.coe_card] at ih ⊢
    exact Nat.add_le_add (by omega) ih

private theorem Step.rank_change (hs : Step h s t) :
    s.map core = t.map core ∨ rank t < rank s := by
  cases hs with
  | move a b c r hb =>
    by_cases ha : Accepts a c
    · left
      simp [core_push, ha, hb]
    · right
      obtain ⟨_, _, _, he⟩ := view a
      have hh := congrArg List.length he
      simp only [List.length_append] at hh
      simp only [rank, Multiset.map_cons, Multiset.sum_cons, core_push, ite_eq_left hb,
        ite_eq_right ha, List.length_append, List.length_singleton]
      omega

private theorem finish_stretch (hw : Walk h n s u) (hk : u.map core = t.map core)
    (he : balls s = balls t) (hf : Fits h t) :
    ∃ m ≤ n + (balls s).card, Walk h m s t := by
  obtain ⟨p, hp, rfl, rfl⟩ := pair_up hk
  obtain ⟨m, hm, hv⟩ := redistribute (hw.balls_eq.symm.trans he) hp hf
  rw [hw.balls_eq]
  exact ⟨_, Nat.add_le_add_left (hm.trans (score_le p)) _, hw.trans hv⟩

-- Delay the final stretch until the next core change.
private theorem compress_aux (hf : Fits h s) (hw : Relation.ReflTransGen (Step h) s t) :
    Fits h t ∧ balls s = balls t ∧ rank t ≤ rank s ∧
      ∃ u n, Walk h n s u ∧ u.map core = t.map core ∧
        n ≤ (rank s - rank t) * ((balls s).card + 1) := by
  induction hw with
  | refl => exact ⟨hf, rfl, le_rfl, s, 0, .nil, rfl, Nat.zero_le _⟩
  | @tail t v _ hs ih =>
    obtain ⟨ht, he, hr, u, n, hw, hk, hn⟩ := ih
    refine ⟨hs.fits ht, he.trans hs.balls_eq, ?_⟩
    rcases hs.rank_change with h | h
    · have hv : rank t = rank v := by unfold rank; rw [h]
      exact ⟨hv ▸ hr, u, n, hw, hk.trans h, by rwa [← hv]⟩
    · obtain ⟨m, hm, hw'⟩ := finish_stretch hw hk he ht
      refine ⟨h.le.trans hr, v, m + 1, hw'.trans (.cons hs .nil), rfl, ?_⟩
      have hl := Nat.mul_le_mul_right ((balls s).card + 1)
        (show rank s - rank t + 1 ≤ rank s - rank v by omega)
      rw [Nat.succ_mul] at hl
      omega

private theorem compress (hf : Fits h s) (hw : Relation.ReflTransGen (Step h) s t) :
    ∃ n ≤ ((balls s).card + 1) * ((balls s).card + 1), Walk h n s t := by
  obtain ⟨ht, he, _, u, n, hw', hk, hn⟩ := compress_aux hf hw
  obtain ⟨m, hm, hv⟩ := finish_stretch hw' hk he ht
  have hb := Nat.mul_le_mul_right ((balls s).card + 1)
    ((Nat.sub_le (rank s) (rank t)).trans (rank_le s))
  refine ⟨m, ?_, hv⟩
  rw [Nat.succ_mul]
  omega

-- A move uses at most one empty bin, so a walk of n moves need only reserve n of them.
private theorem trim {d : ℕ} (hw : Walk h n s t) (hd : n + d ≤ s.count []) :
    ∃ u v, s = Multiset.replicate d [] + u ∧ t = Multiset.replicate d [] + v ∧ Walk h n u v := by
  induction hw with
  | nil =>
    rw [Nat.zero_add] at hd
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (Multiset.le_count_iff_replicate_le.mp hd)
    exact ⟨u, u, hu, hu, .nil⟩
  | @cons s u t n hs hw ih =>
    cases hs with
    | move a b c r hb hl =>
      rw [Multiset.count_cons_of_ne (by simp), Multiset.count_cons] at hd
      have hr : n + d ≤ r.count [] := by split at hd <;> omega
      obtain ⟨q, rfl⟩ := Multiset.le_iff_exists_add.mp
        (Multiset.le_count_iff_replicate_le.mp (show d ≤ r.count [] by omega))
      obtain ⟨u, v, hu, hv, hw'⟩ := ih (by
        rw [Multiset.count_cons, Multiset.count_cons]
        omega)
      rw [← Multiset.add_cons, ← Multiset.add_cons, add_left_cancel_iff] at hu
      subst u
      exact ⟨_, v, by rw [Multiset.add_cons, Multiset.add_cons], hv,
        .cons (.move a b c q hb hl) hw'⟩

/-! ### Passing between ordered configurations and multisets of bins -/

private theorem set_balance {l : Board} {i : ℕ} (hi : i < l.length) (a : Bin) :
    l[i] ::ₘ (↑(l.set i a) : Bins) = a ::ₘ (↑l : Bins) := by
  have he := List.set_eq_take_cons_drop (l := l) l[i] hi
  rw [List.set_getElem_self hi] at he
  rw [List.set_eq_take_cons_drop _ hi, ← Multiset.coe_add, ← Multiset.cons_coe,
    Multiset.add_cons, Multiset.cons_swap]
  conv => rhs; arg 2; rw [he]
  rw [← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons]

private theorem two_sets {l : Board} {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    (hne : i ≠ j) (a b : Bin) : ∃ r : Bins, (↑l : Bins) = l[i] ::ₘ l[j] ::ₘ r ∧
      (↑((l.set i a).set j b) : Bins) = a ::ₘ b ::ₘ r := by
  have aux (x : Bin) := set_balance hi x
  have aux' (x : Bin) := set_balance (l := l.set i x) (i := j) (by simpa) b
  simp only [List.getElem_set_ne hne] at aux'
  let marker := l[j] ++ [0]
  obtain ⟨r, hr⟩ := Multiset.exists_cons_of_mem
    (show l[i] ∈ (↑l : Bins) from Multiset.mem_coe.mpr (List.getElem_mem _))
  have hx (x : Bin) : (↑(l.set i x) : Bins) = x ::ₘ r := by
    apply (Multiset.cons_inj_right l[i]).mp
    rw [aux, hr, Multiset.cons_swap]
  have hj' : l[j] ∈ (↑(l.set i marker) : Bins) := Multiset.mem_coe.mpr
    (List.mem_iff_getElem.mpr ⟨j, by simpa, List.getElem_set_ne hne _⟩)
  rw [hx, Multiset.mem_cons] at hj'
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem (hj'.resolve_left (by
    intro he
    have := congrArg List.length he
    simp [marker] at this))
  refine ⟨q, hr, (Multiset.cons_inj_right l[j]).mp ?_⟩
  rw [aux', hx, Multiset.cons_swap b, Multiset.cons_swap l[j], Multiset.cons_swap b l[j]]

private theorem move_step {l l' : Board} (hv : BallMove h l l') : Step h l l' := by
  obtain ⟨i, j, hn, c, a, ha, hb, hl, rfl⟩ := hv
  obtain ⟨r, hr, hr'⟩ := two_sets i.isLt j.isLt (Fin.val_ne_of_ne hn) a (l[j] ++ [c])
  change l[i.val] = _ at ha
  rw [hr', hr, ha]
  exact .move _ _ _ _ hb hl

private theorem lift_step {l : Board} (hs : Step h l t) :
    ∃ l' : Board, BallMove h l l' ∧ (↑l' : Bins) = t := by
  generalize hl : (↑l : Bins) = s at hs
  cases hs with
  | move a b c r hb hc =>
    obtain ⟨i, hi, ha⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp
      (show a ++ [c] ∈ (↑l : Bins) by rw [hl]; simp))
    let marker := b ++ [0]
    have hm : (↑(l.set i marker) : Bins) = marker ::ₘ b ::ₘ r := by
      apply (Multiset.cons_inj_right l[i]).mp
      rw [set_balance hi, hl, ha, Multiset.cons_swap marker]
    obtain ⟨j, hj, hj'⟩ := List.mem_iff_getElem.mp (Multiset.mem_coe.mp
      (show b ∈ (↑(l.set i marker) : Bins) by rw [hm]; simp))
    have hn : i ≠ j := by
      rintro rfl
      rw [List.getElem_set_self] at hj'
      have := congrArg List.length hj'
      simp [marker] at this
    rw [List.getElem_set_ne hn] at hj'
    rw [List.length_set] at hj
    obtain ⟨r', hr, hr'⟩ := two_sets hi hj hn a (b ++ [c])
    rw [hl, ha, hj', Multiset.cons_inj_right, Multiset.cons_inj_right] at hr
    subst r'
    refine ⟨_, ⟨⟨i, hi⟩, ⟨j, hj⟩, fun he => hn (congrArg Fin.val he), c, a, ha,
      ?_, ?_, ?_⟩, hr'⟩
    · change Accepts l[j] c
      rwa [hj']
    · change l[j].length + 1 ≤ h
      rwa [hj']
    · change (l.set i a).set j (b ++ [c]) = (l.set i a).set j (l[j] ++ [c])
      rw [hj']

private theorem balls_coe (l : Board) : balls ↑l = ↑l.flatten := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.flatten_cons, ← Multiset.coe_add, ← ih, ← Multiset.cons_coe]
    exact Multiset.cons_bind _ _ _

private theorem walk_chain {l : Board} (hw : Walk h n l t)
    (ht : ∀ b ∈ t, b = [] ∨ ∃ c, b = List.replicate h c) :
    ∃ path : List Board, path.length = n ∧ (l :: path).IsChain (BallMove h) ∧
      Sorted h ((l :: path).getLast (by simp)) ∧
      ∀ v ∈ path, v.length = l.length ∧ v.flatten.Perm l.flatten := by
  generalize hl : (↑l : Bins) = s at hw
  induction hw generalizing l with
  | nil =>
    subst_vars
    exact ⟨[], rfl, by simp, fun b hb => ht b (Multiset.mem_coe.mpr hb), by simp⟩
  | @cons s u t n hs hw ih =>
    subst s
    obtain ⟨v, hv, rfl⟩ := lift_step hs
    obtain ⟨p, hp, hc, hlast, hvs⟩ := ih ht rfl
    have hlen : v.length = l.length := by
      obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hv
      simp
    have hperm : v.flatten.Perm l.flatten := by
      rw [← Multiset.coe_eq_coe, ← balls_coe, ← balls_coe]
      exact hs.balls_eq.symm
    refine ⟨v :: p, by simp [hp], List.isChain_cons_cons.mpr ⟨hv, hc⟩, ?_, ?_⟩
    · simpa using hlast
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨hlen, hperm⟩
      · exact ⟨(hvs x hx).1.trans hlen, (hvs x hx).2.trans hperm⟩

private theorem balls_empty (k : ℕ) (l : Board) :
    balls (Multiset.replicate k [] + (↑l : Bins)) = ↑l.flatten := by
  induction k with
  | zero => simpa using balls_coe l
  | succ k ih =>
    rw [Multiset.replicate_succ, Multiset.cons_add]
    simpa [balls] using ih

/-- For a well-formed, solvable ball sort puzzle with `N` balls, one can keep at most
`(N + 1)²` of the available empty bins and solve it in at most `(N + 1)²` moves.
Each configuration after a move has the same number of bins as this reduced initial
configuration and the same multiset of balls as the input. -/
public theorem exists_short_solution {i : BallSortPuzzleInstance} (hf : WellFormed i)
    (hs : BallSortPuzzleFeasible i) :
    ∃ k ≤ i.2.1, k ≤ (i.2.2.flatten.length + 1) ^ 2 ∧
      ∃ path : List (List (List ℕ)), path.length ≤ (i.2.2.flatten.length + 1) ^ 2 ∧
        (initial (i.1, k, i.2.2) :: path).IsChain (BallMove i.1) ∧
        Sorted i.1 ((initial (i.1, k, i.2.2) :: path).getLast (by simp)) ∧
        ∀ v ∈ path, v.length = i.2.2.length + k ∧ v.flatten.Perm i.2.2.flatten := by
  obtain ⟨h, k, l⟩ := i
  obtain ⟨t, ht, hsort⟩ := hs
  have hw : Relation.ReflTransGen (Step h) (↑(initial (h, k, l)) : Bins) t :=
    Relation.ReflTransGen.lift (fun v : Board => (↑v : Bins)) (fun _ _ => move_step) _ _ ht
  have he (j : ℕ) : (↑(initial (h, j, l)) : Bins) = Multiset.replicate j [] + (↑l : Bins) := by
    rw [initial, ← Multiset.coe_add, Multiset.coe_replicate, add_comm]
  have hfit : Fits h (↑(initial (h, k, l)) : Bins) := by
    intro b hb
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hf b hb).le
    · obtain rfl := List.eq_of_mem_replicate hb
      simp
  obtain ⟨n, hn, hw'⟩ := compress hfit hw
  rw [he, balls_empty, Multiset.coe_card, ← pow_two] at hn
  let j := min k n
  have htrim : ∃ v, Walk h n (↑(initial (h, j, l)) : Bins) v ∧
      ∀ b ∈ v, b = [] ∨ ∃ c, b = List.replicate h c := by
    by_cases hk : k ≤ n
    · rw [show j = k from min_eq_left hk]
      exact ⟨_, hw', fun b hb => hsort b (Multiset.mem_coe.mp hb)⟩
    rw [he] at hw'
    obtain ⟨u, v, hu, hv, huv⟩ := trim (d := k - j) hw' (by
      rw [Multiset.count_add, Multiset.count_replicate_self]
      dsimp [j]
      omega)
    have hu' : (↑(initial (h, j, l)) : Bins) = u := by
      rw [he]
      apply add_left_cancel (a := Multiset.replicate (k - j) [])
      rw [← add_assoc, ← Multiset.replicate_add, Nat.sub_add_cancel (min_le_left k n), hu]
    refine ⟨v, hu'.symm ▸ huv, fun b hb => hsort b (Multiset.mem_coe.mp ?_)⟩
    rw [hv]
    exact Multiset.mem_add.mpr (.inr hb)
  obtain ⟨v, hv, hs⟩ := htrim
  obtain ⟨p, hp, hc, hl, hvs⟩ := walk_chain hv hs
  refine ⟨j, min_le_left k n, (min_le_right k n).trans hn, p, hp.trans_le hn, hc, hl, ?_⟩
  intro x hx
  obtain ⟨hxl, hxp⟩ := hvs x hx
  refine ⟨by simpa [initial] using hxl, ?_⟩
  rw [← Multiset.coe_eq_coe, ← balls_coe (initial (h, j, l)), he, balls_empty] at hxp
  exact Multiset.coe_eq_coe.mp hxp

end MetaMathlibExt.Complexity.NPComplete.BallSortPuzzle
