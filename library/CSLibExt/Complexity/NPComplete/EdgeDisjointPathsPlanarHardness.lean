/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EdgeDisjointPathsPlanarDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.BanksWinnerMemNP
import CSLibExt.Complexity.NPComplete.ExactCoverBy3SetsSatDecPolyManyOneRedExactCoverBy3Sets
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.GraphTheory.OpenGardenProblem46634Wanted
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.ProdSigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to edge-disjoint paths in planar graphs

We reduce from exact cover by 3-sets. The supply graph consists of disjoint strips connected
only at two hubs. Each triple has two rails and a guard demand spanning the strip. Its six
signal demands exhaust the six exits to the hubs. The guard cannot change rails: every pin
between them has degree two and is itself a terminal. Consequently the three signals at odd
positions, which have no direct exits, must all leave on the unguarded rail.

For each element and each parity there is a fan with one ordinary spoke per occurrence and one
exceptional spoke to the other hub. A demand to the ordinary hub fills the spare place. Thus
exactly one occurrence uses the exceptional spoke, recovering an exact cover.
-/

namespace MetaMathlibExt.Complexity.NPComplete.EdgeDisjointPathsPlanar

open DisjointConnectingPaths (DisjointConnectingPathsInstance Graph)
open SimpleGraph
open BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding

private abbrev Input := ExactCoverBy3Sets.ExactCoverBy3SetsInstance
private abbrev Table (m n : ℕ) := Fin m → Fin 3 → Fin n
private abbrev Port (m n : ℕ) := (Fin m × Fin 6) ⊕ (Fin n × Bool)

variable {m n : ℕ}

private def half (j : Fin 6) : Fin 3 := ⟨j.val / 2, by omega⟩
private def odd (j : Fin 6) : Bool := decide (j.val % 2 = 1)
private def col (k : Fin 3) (b : Bool) : Fin 6 :=
  ⟨2 * k.val + b.toNat, by cases b <;> simp <;> omega⟩
private def socket (j : Fin 6) : Fin 8 := ⟨j.val + 1, by omega⟩
private def atPin (p : Fin 8) : Fin 6 := ⟨min (p.val - 1) 5, by omega⟩

@[simp] private theorem half_col (k : Fin 3) (b : Bool) : half (col k b) = k := by
  cases b <;> apply Fin.ext <;> simp [half, col]; omega

@[simp] private theorem odd_col (k : Fin 3) (b : Bool) : odd (col k b) = b := by
  cases b <;> simp [odd, col]

@[simp] private theorem col_half (j : Fin 6) : col (half j) (odd j) = j := by
  fin_cases j <;> rfl

@[simp] private theorem atPin_socket (j : Fin 6) : atPin (socket j) = j := by
  apply Fin.ext; simp [socket, atPin]; omega

private def place (a : Table m n) : Port m n → Fin n × Bool
  | .inl (i, j) => (a i (half j), odd j)
  | .inr t => t

private def side : Port m n → Bool
  | .inl (_, j) => odd j
  | .inr (_, b) => !b

private inductive Node (m n : ℕ) where
  | hub (b : Bool)
  | rail (i : Fin m) (b : Bool) (j : Fin 6)
  | pin (i : Fin m) (p : Fin 8)
  | site (x : Fin n) (b : Bool)
  | mid (r : Port m n)

private inductive Wire (m n : ℕ) where
  | tap (i : Fin m) (p : Fin 8) (b : Bool)
  | link (i : Fin m) (b : Bool) (j : Fin 5)
  | exit (i : Fin m) (j : Fin 6)
  | leg (r : Port m n)
  | spoke (r : Port m n)

private inductive Request (m n : ℕ) where
  | guard (i : Fin m)
  | feed (r : Port m n)

open Node

private def ends (a : Table m n) : Wire m n → Node m n × Node m n
  | .tap i p b => (pin i p, rail i b (atPin p))
  | .link i b j => (rail i b j.castSucc, rail i b j.succ)
  | .exit i j => (rail i (odd j) (col (half j) false), hub (odd j))
  | .leg r => (site (place a r).1 (place a r).2, mid r)
  | .spoke r => (mid r, hub (side r))

private def demand (a : Table m n) : Request m n → Node m n × Node m n
  | .guard i => (pin i 0, pin i 7)
  | .feed (.inl (i, j)) => (pin i (socket j), site (a i (half j)) (odd j))
  | .feed (.inr (x, b)) => (hub b, site x b)

-- Connectivity in a set of wires can be tested by cuts. In particular, we can reason about
-- the two endpoint cuts of a demand without fixing an orientation of its path.
private def Joined (a : Table m n) (use : Wire m n → Prop) (s t : Node m n) : Prop :=
  ∀ f : Node m n → Prop, (∀ e, use e → (f (ends a e).1 ↔ f (ends a e).2)) → (f s ↔ f t)

private structure Routing (a : Table m n) where
  use : Request m n → Wire m n → Prop
  unique : ∀ {d d' e}, use d e → use d' e → d = d'
  join : ∀ d, Joined a (use d) (demand a d).1 (demand a d).2

section

variable {a : Table m n} (R : Routing a)

-- Both the cuts around individual switches and the cuts around the fans are tight. A map
-- from demands to wires crossing a cut is injective, so it accounts for every such wire.
private theorem exhaust {α : Type} [Finite α] (d : α → Request m n) (e : α → Wire m n)
    (hd : Function.Injective d) (h : ∀ i, ∃ j, R.use (d i) (e j)) :
    ∀ j, ∃ i, R.use (d i) (e j) := by
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j h
    exact hd (R.unique (h ▸ hf i : R.use (d i) (e (f j))) (hf j))
  intro j
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hi j
  exact ⟨i, hf i⟩

private def inStrip (i : Fin m) : Node m n → Prop
  | .rail l _ _ | .pin l _ => l = i
  | _ => False

private theorem exit_used (i : Fin m) (j : Fin 6) :
    ∃ k, R.use (.feed (.inl (i, j))) (.exit i k) := by
  by_contra! hn
  apply (R.join (.feed (.inl (i, j))) (inStrip i) ?_).mp rfl
  intro e he
  cases e with
  | exit l k => exact iff_of_false (fun h => hn k (h ▸ he)) id
  | _ => simp [ends, inStrip]

private theorem exit_full (i : Fin m) (k : Fin 6) :
    ∃ j, R.use (.feed (.inl (i, j))) (.exit i k) :=
  exhaust R (fun j => .feed (.inl (i, j))) (.exit i) (by intro s t h; simpa using h)
    (exit_used R i) k

private def inFan (a : Table m n) (t : Fin n × Bool) : Node m n → Prop
  | .site x b => (x, b) = t
  | .mid r => place a r = t
  | _ => False

private theorem spoke_used (r : Port m n) :
    ∃ s, R.use (.feed r) (.spoke s) ∧ place a s = place a r := by
  by_contra! hn
  have h := R.join (.feed r) (inFan a (place a r))
  have hh : ∀ e, R.use (.feed r) e →
      (inFan a (place a r) (ends a e).1 ↔ inFan a (place a r) (ends a e).2) := by
    intro e he
    cases e with
    | spoke s => exact iff_of_false (hn s he) id
    | _ => simp [ends, inFan]
  specialize h hh
  rcases r with ⟨i, j⟩ | ⟨x, b⟩ <;> simp [demand, inFan, place] at h

private theorem spoke_full (s : Port m n) :
    ∃ r, R.use (.feed r) (.spoke s) ∧ place a s = place a r := by
  choose f hf using spoke_used R
  have hi : Function.Injective f := by
    intro i j h
    have he : R.use (.feed i) (.spoke (f j)) := by rw [← h]; exact (hf i).1
    exact Request.feed.inj (R.unique he (hf j).1)
  obtain ⟨i, rfl⟩ := Finite.surjective_of_injective hi s
  exact ⟨i, hf i⟩

-- For the hub argument it matters that a demand does not take a *second* exit.
private theorem only_exit {i : Fin m} {d : Request m n} {k l : Fin 6}
    (hk : R.use d (.exit i k)) (hl : R.use d (.exit i l)) : k = l := by
  choose f hf using exit_full R i
  have hi : Function.Surjective f := by
    intro j
    obtain ⟨u, hu⟩ := exit_used R i j
    exact ⟨u, by simpa using R.unique (hf u) hu⟩
  apply Finite.injective_iff_surjective.mpr hi
  simpa using (R.unique (hf k) hk).trans (R.unique hl (hf l))

private theorem only_spoke {d : Request m n} {k l : Port m n}
    (hk : R.use d (.spoke k)) (hl : R.use d (.spoke l)) : k = l := by
  choose f hf using spoke_full R
  have hi : Function.Surjective f := by
    intro j
    obtain ⟨u, hu, _⟩ := spoke_used R j
    exact ⟨u, Request.feed.inj (R.unique (hf u).1 hu)⟩
  apply Finite.injective_iff_surjective.mpr hi
  exact Request.feed.inj ((R.unique (hf k).1 hk).trans (R.unique hl (hf l).1))

private def hubCut (b : Bool) : Node m n → Prop
  | .hub c => c = b
  | _ => False

private theorem same_hub {i : Fin m} {j k : Fin 6} {s : Port m n}
    (he : R.use (.feed (.inl (i, j))) (.exit i k))
    (hs : R.use (.feed (.inl (i, j))) (.spoke s)) : side s = odd k := by
  by_contra hn
  -- Put the entire strip on the side of its chosen hub.
  have h := R.join (.feed (.inl (i, j))) (fun v => inStrip i v ∨ hubCut (odd k) v)
  refine Or.elim ((h ?_).mp (Or.inl rfl)) (fun h => h) (fun h => h)
  intro e hu
  cases e with
  | exit l u =>
    obtain ⟨v, hv⟩ := exit_full R l u
    obtain ⟨rfl, rfl⟩ : l = i ∧ v = j := by simpa using R.unique hv hu
    rw [only_exit R hu he]
    simp [ends, inStrip, hubCut]
  | spoke r => rw [only_spoke R hu hs]; simp [ends, inStrip, hubCut, hn]
  | _ => simp [ends, inStrip, hubCut]

private theorem dummy_hub {x : Fin n} {b : Bool} {s : Port m n}
    (hs : R.use (.feed (.inr (x, b))) (.spoke s)) : side s = b := by
  by_contra hn
  apply (R.join (.feed (.inr (x, b))) (hubCut b) ?_).mp rfl
  intro e hu
  cases e with
  | exit i j =>
    obtain ⟨l, hl⟩ := exit_full R i j
    cases R.unique hl hu
  | spoke r => rw [only_spoke R hu hs]; simp [ends, hubCut, hn]
  | _ => simp [ends, hubCut]

private def endpoint (a : Table m n) (d : Request m n) (v : Node m n) : Prop :=
  v = (demand a d).1 ∨ v = (demand a d).2

private theorem pin_terminal (a : Table m n) (i : Fin m) (p : Fin 8) :
    ∃ d, endpoint a d (pin i p) := by
  by_cases h : p = 0 ∨ p = 7
  · exact ⟨.guard i, by simpa [endpoint, demand]⟩
  let j : Fin 6 := ⟨p.val - 1, by omega⟩
  exact ⟨.feed (.inl (i, j)), .inl (by simp [demand, socket, j, Fin.ext_iff]; omega)⟩

private theorem tap_used {i : Fin m} {p : Fin 8} {d : Request m n}
    (hd : endpoint a d (pin i p)) : ∃ b, R.use d (.tap i p b) := by
  by_contra! hn
  have h := R.join d (fun v => v = pin i p)
  have he : ∀ e, R.use d e → ((ends a e).1 = pin i p ↔ (ends a e).2 = pin i p) := by
    intro e hu
    cases e <;> simp [ends]
    grind
  have ne : (demand a d).1 ≠ (demand a d).2 := by
    rcases d with i | (⟨i, j⟩ | ⟨x, b⟩) <;> simp [demand]
  specialize h he
  unfold endpoint at hd
  grind

-- A cut on rail vertices extends over each degree-two pin. Only at the demand's own endpoints
-- do we need both possible neighbours to be on the prescribed side of the cut.
private theorem rail_cut (d : Request m n) (f : Node m n → Prop)
    (hp : ∀ i p, endpoint a d (pin i p) → ∀ b, f (pin i p) ↔ f (rail i b (atPin p)))
    (hl : ∀ i b j, R.use d (.link i b j) → (f (rail i b j.castSucc) ↔ f (rail i b j.succ)))
    (he : ∀ i j, R.use d (.exit i j) →
      (f (rail i (odd j) (col (half j) false)) ↔ f (hub (odd j))))
    (hf : ∀ t b, ¬f (site t b)) (hm : ∀ r, ¬f (mid r)) (hh : ∀ b, ¬f (hub b)) :
    f (demand a d).1 ↔ f (demand a d).2 := by
  let g : Node m n → Prop
    | .pin i p => ∃ b, R.use d (.tap i p b) ∧ f (rail i b (atPin p))
    | v => f v
  have ep (v) (hv : endpoint a d v) : g v ↔ f v := by
    cases v with
    | pin i p =>
      obtain ⟨b, hb⟩ := tap_used R hv
      exact ⟨fun ⟨c, _, hc⟩ => (hp i p hv c).mpr hc, fun h => ⟨b, hb, (hp i p hv b).mp h⟩⟩
    | _ => rfl
  rw [← ep _ (.inl rfl), ← ep _ (.inr rfl)]
  apply R.join
  intro e hu
  cases e with
  | tap i p b =>
    refine ⟨?_, fun h => ⟨b, hu, h⟩⟩
    rintro ⟨c, hc, h⟩
    obtain ⟨d', hd'⟩ := pin_terminal a i p
    obtain ⟨u, hv⟩ := tap_used R hd'
    by_cases hbc : b = c
    · subst c; exact h
    have hd : d' = d := by
      rcases show u = b ∨ u = c by cases u <;> cases b <;> cases c <;> simp_all with rfl | rfl
      · exact R.unique hv hu
      · exact R.unique hv hc
    subst d'
    exact (hp i p hd' b).mp ((hp i p hd' c).mpr h)
  | link i b j => exact hl i b j hu
  | exit i j => exact he i j hu
  | leg r => exact iff_of_false (hf _ _) (hm _)
  | spoke r => exact iff_of_false (hm _) (hh _)

private theorem blocked (i : Fin m) : ∃ b, ∀ j, R.use (.guard i) (.link i b j) := by
  by_contra! hn
  choose gap hg using hn
  let f : Node m n → Prop
    | .rail l b j => l = i ∧ j.val ≤ (gap b).val
    | .pin l p => l = i ∧ p = 0
    | _ => False
  have h := rail_cut R (.guard i) f
  suffices f (demand a (.guard i)).1 ↔ f (demand a (.guard i)).2 by simp [f, demand] at this
  apply h
  · intro l p hp b
    simp only [endpoint, demand, Node.pin.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [f, atPin]
  · intro l b j hu
    by_cases hli : l = i
    · subst l
      have hne : j ≠ gap b := by rintro rfl; exact hg b hu
      simp [f]; omega
    · simp [f, hli]
  · intro l j hu
    obtain ⟨k, hk⟩ := exit_full R l j
    cases R.unique hu hk
  · intros; exact id
  · intros; exact id
  · intros; exact id

private theorem odd_exit {i : Fin m} {b : Bool}
    (hb : ∀ j, R.use (.guard i) (.link i b j)) {j k : Fin 6} (hj : odd j = true)
    (he : R.use (.feed (.inl (i, j))) (.exit i k)) : odd k ≠ b := by
  intro hk
  let f : Node m n → Prop
    | .rail l c u => l = i ∧ (c ≠ b ∨ odd u = true)
    | .pin l p => l = i ∧ p = socket j
    | _ => False
  have h := rail_cut R (.feed (.inl (i, j))) f
  refine (h ?_ ?_ ?_ (by intros; exact id) (by intros; exact id) (by intros; exact id)).mp
    ⟨rfl, rfl⟩
  · intro l p hp c
    simp only [endpoint, demand, Node.pin.injEq, reduceCtorEq, or_false] at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp [f, hj]
  · intro l c u hu
    by_cases hli : l = i
    · subst l
      have hcb : c ≠ b := by rintro rfl; cases R.unique hu (hb u)
      simp [f, hcb]
    · simp [f, hli]
  · intro l u hu
    obtain ⟨v, hv⟩ := exit_full R l u
    obtain ⟨rfl, rfl⟩ : l = i ∧ v = j := by simpa using R.unique hv hu
    rw [only_exit R hu he]
    simp [f, hk]

private def Cover (a : Table m n) : Prop :=
  ∃ pick : Fin m → Bool, ∀ x, ∃! p : Fin m × Fin 3, pick p.1 = true ∧ a p.1 p.2 = x

include R in
private theorem read_cover : Cover a := by
  choose pick h using blocked R
  have test (i : Fin m) (k : Fin 3) : pick i = true ↔
      R.use (.feed (.inl (i, col k true))) (.spoke (.inr (a i k, true))) := by
    obtain ⟨u, hu⟩ := exit_used R i (col k true)
    have hn := odd_exit R (h i) (odd_col k true) hu
    constructor
    · intro hi
      obtain ⟨s, hs, he⟩ := spoke_used R (.inl (i, col k true))
      have hh := same_hub R hu hs
      rcases s with ⟨l, v⟩ | ⟨x, b⟩
      · simp only [place, half_col, odd_col, Prod.mk.injEq] at he
        exact False.elim (hn (hh.symm.trans (he.2.trans hi.symm)))
      · simp [place] at he
        simpa [he.1, he.2] using hs
    · intro hs
      have hh := same_hub R hu hs
      simp [side] at hh
      cases hi : pick i <;> simp_all only [ne_eq, Bool.not_eq_true, not_true_eq_false]
  refine ⟨pick, fun x => ?_⟩
  obtain ⟨r, hr, hx⟩ := spoke_full R (.inr (x, true))
  rcases r with ⟨i, j⟩ | ⟨y, b⟩
  · simp only [place, Prod.mk.injEq] at hx
    have heq : col (half j) true = j := by rw [hx.2, col_half]
    refine ⟨(i, half j), ⟨(test i (half j)).mpr ?_, hx.1.symm⟩, ?_⟩
    · rwa [heq, ← hx.1]
    · rintro ⟨l, k⟩ ⟨hl, hxl⟩
      have hu := (test l k).mp hl
      rw [hxl] at hu
      obtain ⟨rfl, hkj⟩ : l = i ∧ col k true = j := by simpa using R.unique hu hr
      simp [← hkj]
  · have hh := dummy_hub R hr
    simp [place] at hx
    simp [side, ← hx.2] at hh

end

-- In a cover the unique chosen occurrence of each element trades its ordinary spoke for
-- the exceptional one. The demand from the ordinary hub uses the vacated spoke.
private def owner (a : Table m n) (pick : Fin m → Bool) (sel : Fin n → Fin m × Fin 3) :
    Wire m n → Request m n
  | .tap i p _ => if p = 0 ∨ p = 7 then .guard i else .feed (.inl (i, atPin p))
  | .link i b j => if b = pick i then .guard i else .feed (.inl (i, j.succ))
  | .exit i j => .feed (.inl (i, col (half j) (decide (odd j ≠ pick i))))
  | .leg (.inl (i, j)) | .spoke (.inl (i, j)) =>
    if pick i then .feed (.inr (a i (half j), odd j)) else .feed (.inl (i, j))
  | .leg (.inr (x, b)) | .spoke (.inr (x, b)) => .feed (.inl ((sel x).1, col (sel x).2 b))

private theorem route_cover {a : Table m n} (h : Cover a) : Nonempty (Routing a) := by
  obtain ⟨pick, hp⟩ := h
  choose sel hs hu using fun x => (hp x : ∃ p, _ ∧ ∀ y, _ → y = p)
  let o := owner a pick sel
  refine ⟨fun d e => o e = d, fun h h' => h.symm.trans h', ?_⟩
  intro d f hf
  have onWire (e) (he : o e = d) := hf e he
  have fan (r : Port m n) (hr : o (.leg r) = d) :
      f (hub (side r)) ↔ f (site (place a r).1 (place a r).2) := by
    have he : o (.spoke r) = d := by rcases r with ⟨i, j⟩ | ⟨x, b⟩ <;> exact hr
    exact ((onWire (.leg r) hr).trans (onWire (.spoke r) he)).symm
  clear hf
  rcases d with i | (⟨i, j⟩ | ⟨x, b⟩)
  · have step (j : Fin 5) : f (rail i (pick i) j.castSucc) ↔ f (rail i (pick i) j.succ) :=
      onWire (.link i (pick i) j) (by simp [o, owner])
    exact (onWire (.tap i 0 (pick i)) rfl).trans ((step 0).trans ((step 1).trans
      ((step 2).trans ((step 3).trans ((step 4).trans (onWire (.tap i 7 (pick i)) rfl).symm)))))
  · let b := if pick i then !(odd j) else odd j
    have tap : f (pin i (socket j)) ↔ f (rail i b j) := by
      have hn : ¬(socket j = 0 ∨ socket j = 7) := by fin_cases j <;> decide
      simpa only [ends, atPin_socket] using onWire (.tap i (socket j) b) (by simp [o, owner, hn])
    have along : f (rail i b j) ↔ f (rail i b (col (half j) false)) := by
      by_cases hj : odd j = true
      · let u : Fin 5 := ⟨j.val - 1, by omega⟩
        have he : u.succ = j ∧ u.castSucc = col (half j) false := by
          simp [odd] at hj
          constructor <;> apply Fin.ext <;> simp [u, col, half] <;> omega
        have hne : b ≠ pick i := by unfold b; rw [hj]; cases pick i <;> decide
        simpa [ends, he.1, he.2] using
          (onWire (.link i b u) (by simp [o, owner, hne, he.1])).symm
      · rw [← Bool.not_eq_true _ |>.mp hj, col_half]
    have leave : f (rail i b (col (half j) false)) ↔ f (hub b) := by
      have he : decide (b ≠ pick i) = odd j := by
        unfold b; cases pick i <;> cases odd j <;> decide
      simpa [ends] using onWire (.exit i (col (half j) b)) (by simp [o, owner, he])
    refine tap.trans (along.trans (leave.trans ?_))
    cases hi : pick i with
    | false => simpa [b, hi, place, side, demand] using fan (.inl (i, j)) (by simp [o, owner, hi])
    | true =>
      have he := hu (a i (half j)) (i, half j) ⟨hi, rfl⟩
      simpa [b, hi, place, side, demand] using fan (.inr (a i (half j), odd j))
        (by simp [o, owner, ← he])
  · have h := hs x
    simpa [side, place, demand, h.2] using fan (.inl ((sel x).1, col (sel x).2 b))
      (by simp [o, owner, h.1, h.2])

/-! ### Numbering vertices and listing edges and demands -/

private def size (m n : ℕ) := 2 + 26 * m + 4 * n

private def num : Node m n → ℕ
  | .hub b => b.toNat
  | .rail i b j => 2 + 26 * i.val + 6 * b.toNat + j.val
  | .pin i p => 2 + 26 * i.val + 12 + p.val
  | .site x b => 2 + 26 * m + 4 * x.val + b.toNat
  | .mid (.inl (i, j)) => 2 + 26 * i.val + 20 + j.val
  | .mid (.inr (x, b)) => 2 + 26 * m + 4 * x.val + 2 + b.toNat

private theorem num_lt (v : Node m n) : num v < size m n := by
  rcases v with b | ⟨i, b, j⟩ | ⟨i, p⟩ | ⟨x, b⟩ | (⟨i, j⟩ | ⟨x, b⟩) <;>
    simp [num, size] <;> try cases b <;> simp <;> omega
  all_goals omega

private theorem num_inj : Function.Injective (num (m := m) (n := n)) := by
  rintro (b | ⟨i, b, j⟩ | ⟨i, p⟩ | ⟨x, b⟩ | (⟨i, j⟩ | ⟨x, b⟩))
    (c | ⟨l, c, k⟩ | ⟨l, q⟩ | ⟨y, c⟩ | (⟨l, k⟩ | ⟨y, c⟩)) <;>
    simp only [num, Node.hub.injEq, Node.rail.injEq, Node.pin.injEq, Node.site.injEq,
      Node.mid.injEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] <;>
    (try cases b) <;> (try cases c) <;> (try simp) <;> omega

private def index (v : Node m n) : Fin (size m n) := ⟨num v, num_lt v⟩

private theorem index_inj : Function.Injective (index (m := m) (n := n)) :=
  fun _ _ h => num_inj (congrArg Fin.val h)

private noncomputable def numbering (m n : ℕ) : Node m n ≃ Fin (size m n) := by
  let T := Bool ⊕ (Fin m × Bool × Fin 6) ⊕ (Fin m × Fin 8) ⊕ (Fin n × Bool) ⊕ Port m n
  let f : T → Node m n
    | .inl b => hub b
    | .inr (.inl (i, b, j)) => rail i b j
    | .inr (.inr (.inl (i, p))) => pin i p
    | .inr (.inr (.inr (.inl (x, b)))) => site x b
    | .inr (.inr (.inr (.inr r))) => mid r
  have hf : Function.Injective f := by
    rintro (b | ⟨i, b, j⟩ | ⟨i, p⟩ | ⟨x, b⟩ | r) (c | ⟨l, c, k⟩ | ⟨l, q⟩ | ⟨y, c⟩ | s) <;>
      simp [f] <;> grind
  have hbij : Function.Bijective (index ∘ f) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨index_inj.comp hf, by rw [Fintype.card_fin]; simp [T, Port, size]; omega⟩
  exact Equiv.ofBijective index ⟨index_inj, fun v => by
    obtain ⟨x, hx⟩ := hbij.2 v
    exact ⟨f x, hx⟩⟩

private def bits := [false, true]

private def ports (m n : ℕ) : List (Port m n) :=
  ((List.finRange m ×ˢ List.finRange 6).map Sum.inl) ++ ((List.finRange n ×ˢ bits).map Sum.inr)

private def wires (m n : ℕ) : List (Wire m n) :=
  (List.finRange m ×ˢ (List.finRange 8 ×ˢ bits)).map (fun t => Wire.tap t.1 t.2.1 t.2.2) ++
  (List.finRange m ×ˢ (bits ×ˢ List.finRange 5)).map (fun t => Wire.link t.1 t.2.1 t.2.2) ++
  (List.finRange m ×ˢ List.finRange 6).map (fun t => Wire.exit t.1 t.2) ++
  (ports m n).map Wire.leg ++ (ports m n).map Wire.spoke

private def requests (m n : ℕ) : List (Request m n) :=
  (List.finRange m).map Request.guard ++ (ports m n).map Request.feed

@[simp] private theorem mem_bits (b : Bool) : b ∈ bits := by cases b <;> decide

@[simp] private theorem mem_ports (r : Port m n) : r ∈ ports m n := by
  rcases r with ⟨i, j⟩ | ⟨x, b⟩ <;> simp [ports, List.mem_product]

private theorem mem_wires (e : Wire m n) : e ∈ wires m n := by
  cases e <;> simp [wires, List.mem_product, Prod.exists]

private theorem mem_requests (d : Request m n) : d ∈ requests m n := by
  cases d <;> simp [requests]

private theorem ports_nodup (m n : ℕ) : (ports m n).Nodup := by
  rw [ports, List.nodup_append]
  refine ⟨((List.nodup_finRange m).product (List.nodup_finRange 6)).map Sum.inl_injective,
    ((List.nodup_finRange n).product (show bits.Nodup by decide)).map Sum.inr_injective, ?_⟩
  simp

private theorem wires_nodup (m n : ℕ) : (wires m n).Nodup := by
  have hb : bits.Nodup := by decide
  have h := List.nodup_finRange m
  simp only [wires, List.nodup_append, List.forall_mem_append, List.forall_mem_map]
  refine ⟨⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, (ports_nodup m n).map (fun _ _ => Wire.leg.inj), ?_⟩,
    (ports_nodup m n).map (fun _ _ => Wire.spoke.inj), ?_⟩
  · exact (h.product ((List.nodup_finRange 8).product hb)).map (by rintro ⟨i, p, b⟩ ⟨l, q, c⟩; simp)
  · exact (h.product (hb.product (List.nodup_finRange 5))).map (by rintro ⟨i, b, j⟩ ⟨l, c, k⟩; simp)
  · simp
  · exact (h.product (List.nodup_finRange 6)).map (by rintro ⟨i, j⟩ ⟨l, k⟩; simp)
  all_goals simp

private theorem requests_nodup (m n : ℕ) : (requests m n).Nodup := by
  rw [requests, List.nodup_append]
  exact ⟨(List.nodup_finRange m).map (fun _ _ => Request.guard.inj),
    (ports_nodup m n).map (fun _ _ => Request.feed.inj), by simp only [List.forall_mem_map]; simp⟩

private def pairNum (p : Node m n × Node m n) : ℕ × ℕ := (num p.1, num p.2)

private abbrev build (a : Table m n) : DisjointConnectingPathsInstance :=
  (size m n, (wires m n).map (pairNum ∘ ends a), (requests m n).map (pairNum ∘ demand a))

private theorem wire_ne (a : Table m n) (e : Wire m n) : (ends a e).1 ≠ (ends a e).2 := by
  cases e with
  | link i b j =>
    intro h
    have := congrArg Fin.val (Node.rail.inj h).2.2
    simp at this
  | _ => simp [ends]

private theorem not_reverse (a : Table m n) (e e' : Wire m n) :
    (ends a e).1 = (ends a e').2 → (ends a e).2 ≠ (ends a e').1 := by
  cases e <;> cases e' <;> simp only [ends, Node.rail.injEq, ne_eq, reduceCtorEq,
    not_false_eq_true, false_implies, implies_true]
  rintro ⟨_, _, h⟩ ⟨_, _, h'⟩
  have h₁ := congrArg Fin.val h
  have h₂ := congrArg Fin.val h'
  simp only [Fin.val_castSucc, Fin.val_succ] at h₁ h₂
  omega

private theorem ends_inj (a : Table m n) : Function.Injective (ends a) := by
  intro e e' he
  cases e <;> cases e' <;> simp [ends] at he ⊢ <;> try grind
  obtain ⟨⟨rfl, ho, hc⟩, _⟩ := he
  have hh := congrArg half hc
  simp only [half_col] at hh
  exact ⟨rfl, by simpa using congrArg₂ col hh ho⟩

private def edge (a : Table m n) (e : Wire m n) : Sym2 (Fin (size m n)) :=
  s(index (ends a e).1, index (ends a e).2)

private theorem edge_inj (a : Table m n) : Function.Injective (edge a) := by
  intro e e' h
  simp only [edge, Sym2.eq_iff, index_inj.eq_iff] at h
  exact h.elim (fun h => ends_inj a (Prod.ext h.1 h.2))
    (fun h => False.elim (not_reverse a e e' h.1 h.2))

private theorem adj_wire (a : Table m n) (e : Wire m n) :
    (Graph (build a)).Adj (index (ends a e).1) (index (ends a e).2) :=
  ⟨index_inj.ne (wire_ne a e), Or.inl (List.mem_map.mpr ⟨e, mem_wires e, rfl⟩)⟩

private theorem wire_of_adj {a : Table m n} {v w : Fin (size m n)}
    (h : (Graph (build a)).Adj v w) : ∃ e, s(v, w) = edge a e := by
  rcases h.2 with h | h
  · obtain ⟨e, _, he⟩ := List.mem_map.mp h
    exact ⟨e, Sym2.eq_iff.mpr (.inl ⟨Fin.ext (congrArg Prod.fst he.symm),
      Fin.ext (congrArg Prod.snd he.symm)⟩)⟩
  · obtain ⟨e, _, he⟩ := List.mem_map.mp h
    exact ⟨e, Sym2.eq_iff.mpr (.inr ⟨Fin.ext (congrArg Prod.snd he.symm),
      Fin.ext (congrArg Prod.fst he.symm)⟩)⟩

private def label (a : Table m n) (i : Fin (build a).2.2.length) : Request m n :=
  (requests m n).get ⟨i.val, by simpa [build] using i.isLt⟩

private theorem label_spec (a : Table m n) (i : Fin (build a).2.2.length) :
    (build a).2.2.get i = pairNum (demand a (label a i)) := by
  simp [build, label, List.get_eq_getElem]

private theorem label_inj (a : Table m n) : Function.Injective (label a) := by
  intro i j h
  have he := (requests_nodup m n).get_inj_iff.mp h
  exact Fin.ext (congrArg (Fin.val (n := (requests m n).length)) he)

private theorem label_onto (a : Table m n) : Function.Surjective (label a) := by
  intro d
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (mem_requests d)
  exact ⟨⟨i.val, by simp⟩, hi⟩

-- Applying a cut to a path and, conversely, applying all cuts to the region reachable
-- by a walk in assigned wires gives the precise bridge to the problem's path predicate.
private theorem walk_cut {a : Table m n} (f : Node m n → Prop) {v w : Fin (size m n)}
    (p : (Graph (build a)).Walk v w)
    (h : ∀ e, edge a e ∈ p.edges → (f (ends a e).1 ↔ f (ends a e).2)) :
    f ((numbering m n).symm v) ↔ f ((numbering m n).symm w) := by
  induction p with
  | nil => rfl
  | @cons u v w ha p ih =>
    refine Iff.trans ?_ (ih (fun e he => h e (List.mem_cons_of_mem _ he)))
    obtain ⟨e, he⟩ := wire_of_adj ha
    have ht := h e (List.mem_cons.mpr (.inl he.symm))
    change s(u, v) = s(numbering m n (ends a e).1, numbering m n (ends a e).2) at he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [Equiv.symm_apply_apply]
    · exact ht
    · exact ht.symm

private theorem routing_of_paths {a : Table m n} (h : EdgeDisjointPathsPlanarFeasible (build a)) :
    Nonempty (Routing a) := by
  obtain ⟨ps, ht, hd⟩ := h
  choose ix hi using label_onto a
  refine ⟨fun d e => edge a e ∈ (ps (ix d)).2.2.edges, ?_, ?_⟩
  · intro d d' e he he'
    by_cases h : ix d = ix d'
    · rw [← hi d, h, hi]
    · exact False.elim (hd _ _ h he he')
  · intro d f hf
    have h := walk_cut f (ps (ix d)).2.2 hf
    obtain ⟨hv, hw, _⟩ := ht (ix d)
    rw [label_spec, hi] at hv hw
    have hv' : (ps (ix d)).1 = numbering m n (demand a d).1 := Fin.ext hv
    have hw' : (ps (ix d)).2.1 = numbering m n (demand a d).2 := Fin.ext hw
    rwa [hw', hv', Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

private theorem path_of_join {a : Table m n} {use : Wire m n → Prop} {s t : Node m n}
    (h : Joined a use s t) :
    ∃ p : (Graph (build a)).Walk (index s) (index t), p.IsPath ∧
      ∀ z ∈ p.edges, ∃ e, use e ∧ z = edge a e := by
  let ok := fun z => ∃ e, use e ∧ z = edge a e
  let f := fun u => ∃ p : (Graph (build a)).Walk (index u) (index t), ∀ z ∈ p.edges, ok z
  have ht : f t := ⟨.nil, fun _ hz => False.elim (List.not_mem_nil hz)⟩
  have step (u v : Node m n) (ha : (Graph (build a)).Adj (index u) (index v))
      (he : ok s(index u, index v)) (hv : f v) : f u := by
    obtain ⟨p, hp⟩ := hv
    exact ⟨.cons ha p, fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ he) (hp z)⟩
  have hs : f s := by
    refine (h f ?_).mpr ht
    intro e hu
    exact ⟨step _ _ (adj_wire a e).symm ⟨e, hu, Sym2.eq_swap⟩,
      step _ _ (adj_wire a e) ⟨e, hu, rfl⟩⟩
  obtain ⟨p, hp⟩ := hs
  exact ⟨p.toPath.val, p.toPath.property, fun z hz => hp z (p.edges_toPath_subset_edges hz)⟩

private theorem paths_of_routing {a : Table m n} (R : Routing a) :
    EdgeDisjointPathsPlanarFeasible (build a) := by
  choose p hp hu using fun d => path_of_join (R.join d)
  refine ⟨fun i => ⟨_, _, p (label a i)⟩, fun i => ?_, ?_⟩
  · rw [label_spec]
    exact ⟨rfl, rfl, hp _⟩
  · intro i j hij z hz hz'
    obtain ⟨e, he, rfl⟩ := hu _ z hz
    obtain ⟨e', he', h⟩ := hu _ _ hz'
    cases edge_inj a h
    exact hij (label_inj a (R.unique he he'))

/-! ### A straight-line drawing in five horizontal levels -/

private abbrev Point := ℕ × ℕ
private noncomputable def realPt (v : Point) : ℝ × ℝ := (v.1, v.2)

private def UnitStep (a b : Point) : Prop :=
  (a.2 = b.2 ∧ b.1 = a.1 + 1) ∨ a.2 + 1 = b.2 ∨ b.2 + 1 = a.2

private def Ordered (a b c d : Point) : Prop :=
  a.2 ≠ b.2 → c.2 ≠ d.2 → a.2 + b.2 = c.2 + d.2 →
    a.2 = c.2 ∧ ((a.1 ≤ c.1 ∧ b.1 ≤ d.1) ∨ (c.1 ≤ a.1 ∧ d.1 ≤ b.1))

-- The interior of a unit interval between integer levels can only meet the same band.
private theorem band {a b c d : ℕ} {t u : ℝ} (hab : a + 1 = b ∨ b + 1 = a)
    (hcd : c ≤ d + 1 ∧ d ≤ c + 1) (ht : 0 < t) (ht' : t < 1) (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h : (a : ℝ) + t * (b - (a : ℝ)) = c + u * (d - (c : ℝ))) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have h₁ : (↑(min a b) : ℝ) < c + u * (d - (c : ℝ)) ∧
      c + u * (d - (c : ℝ)) < ↑(max a b) := by
    rw [← h]
    rcases hab with rfl | rfl <;> simp <;> constructor <;> linarith
  have h₂ : (↑(min c d) : ℝ) ≤ c + u * (d - (c : ℝ)) ∧
      c + u * (d - (c : ℝ)) ≤ ↑(max c d) := by
    rcases le_total c d with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      have : (c : ℝ) ≤ d := by exact_mod_cast hle
      constructor <;> nlinarith
    · rw [min_eq_right hle, max_eq_left hle]
      have : (d : ℝ) ≤ c := by exact_mod_cast hle
      constructor <;> nlinarith
  have h₃ : min a b < max c d := by exact_mod_cast h₁.1.trans_le h₂.2
  have h₄ : min c d < max a b := by exact_mod_cast h₂.1.trans_lt h₁.2
  omega

private theorem equal_x {x y z w : ℕ} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hle : x ≤ z ∧ y ≤ w) (h : (x : ℝ) + t * (y - (x : ℝ)) = z + t * (w - (z : ℝ))) :
    x = z ∧ y = w := by
  have hx : (x : ℝ) ≤ z := by exact_mod_cast hle.1
  have hy : (y : ℝ) ≤ w := by exact_mod_cast hle.2
  constructor
  · by_contra hn
    have : (x : ℝ) < z := by exact_mod_cast lt_of_le_of_ne hle.1 hn
    nlinarith
  · by_contra hn
    have : (y : ℝ) < w := by exact_mod_cast lt_of_le_of_ne hle.2 hn
    nlinarith

private theorem endpoint_only {a b c d : Point} (hab : UnitStep a b) (hcd : UnitStep c d)
    (ho : Ordered a b c d) (hne : ¬(a = c ∧ b = d)) {p : ℝ × ℝ}
    (hp : p ∈ Segment (realPt a) (realPt b)) (hq : p ∈ Segment (realPt c) (realPt d)) :
    p = realPt a ∨ p = realPt b := by
  obtain ⟨t, ht, ht', hx, hy⟩ := hp
  obtain ⟨u, hu, hu', hx', hy'⟩ := hq
  rcases ht.eq_or_lt with rfl | ht
  · exact .inl (Prod.ext (by simpa using hx) (by simpa using hy))
  rcases ht'.eq_or_lt with rfl | ht'
  · exact .inr (Prod.ext (by simpa using hx) (by simpa using hy))
  have ex := hx.symm.trans hx'
  have ey := hy.symm.trans hy'
  simp only [realPt] at ex ey
  exfalso
  apply hne
  unfold UnitStep at hab hcd
  rcases hab with ⟨hab, hw⟩ | hab
  · have hnc (z : ℕ) (h : (a.1 : ℝ) + t * (b.1 - (a.1 : ℝ)) = z) : False := by
      have := band (Or.inl hw.symm) (c := z) (d := z) (u := 0) (by omega) ht ht'
        le_rfl (by norm_num) (by simpa using h)
      omega
    rcases hu.eq_or_lt with rfl | hu
    · exact (hnc c.1 (by simpa using ex)).elim
    rcases hu'.eq_or_lt with rfl | hu'
    · exact (hnc d.1 (by simpa using ex)).elim
    have hc : c.2 = d.2 := by
      by_contra hn
      have := band (show c.2 + 1 = d.2 ∨ d.2 + 1 = c.2 by omega) (by omega)
        hu hu' ht.le ht'.le ey.symm
      omega
    have h1 : a.2 = c.2 := by simpa [← hab, ← hc] using ey
    have := band (Or.inl hw.symm) (by omega) ht ht' hu.le hu'.le ex
    exact ⟨Prod.ext (by omega) (by omega), Prod.ext (by omega) (by omega)⟩
  · have hv := band hab (by omega) ht ht' hu hu' ey
    obtain ⟨h1, hl⟩ := ho (by omega) (by omega) (by omega)
    have h2 : b.2 = d.2 := by omega
    rw [← h1, ← h2] at ey
    have hne' : (b.2 : ℝ) ≠ a.2 := by exact_mod_cast (show b.2 ≠ a.2 by omega)
    have he : t = u := mul_right_cancel₀ (sub_ne_zero.mpr hne') (add_left_cancel ey)
    subst u
    rcases hl with hl | hl
    · have h := equal_x ht ht' hl ex
      exact ⟨Prod.ext h.1 h1, Prod.ext h.2 h2⟩
    · have h := equal_x ht ht' hl ex.symm
      exact ⟨Prod.ext h.1.symm h1, Prod.ext h.2.symm h2⟩

-- Each switch takes eight consecutive columns. The remaining columns are partitioned into
-- blocks of width `size m n`, one block per fan, with distinct offsets for its spokes.
private def block (m : ℕ) (t : Fin n × Bool) :=
  8 * m + num (site (m := m) t.1 t.2) * size m n

private def pos (a : Table m n) : Node m n → Point
  | .hub b => (0, 4 * b.toNat)
  | .rail i b j => (8 * i.val + j.val + 1, 1 + 2 * b.toNat)
  | .pin i p => (8 * i.val + p.val, 2)
  | .site x b => (block m (x, b), 2)
  | .mid r => (block m (place a r) + num (mid r), 1 + 2 * (side r).toNat)

private theorem block_lt (m : ℕ) {t u : Fin n × Bool} (h : block m t < block m u)
    {k : ℕ} (hk : k < size m n) : block m t + k < block m u := by
  unfold block at *
  have hs : num (site (m := m) t.1 t.2) < num (site (m := m) u.1 u.2) := by
    by_contra! hle
    have := Nat.mul_le_mul_right (size m n) hle
    omega
  have := Nat.mul_le_mul_right (size m n) hs
  rw [Nat.succ_mul] at this
  omega

private theorem pos_inj (a : Table m n) : Function.Injective (pos a) := by
  have low (t : Fin n × Bool) : 8 * m ≤ block m t := Nat.le_add_right ..
  have binj {x y : Fin n} {b c : Bool} (h : block m (x, b) = block m (y, c)) : x = y ∧ b = c := by
    have hp : 0 < size m n := by unfold size; omega
    exact Node.site.inj (num_inj (Nat.eq_of_mul_eq_mul_right hp (Nat.add_left_cancel h)))
  have minj {r s : Port m n}
      (h : block m (place a r) + num (mid r) = block m (place a s) + num (mid s)) : r = s := by
    rcases lt_trichotomy (block m (place a r)) (block m (place a s)) with hl | he | hg
    · have := block_lt m hl (num_lt (mid r)); omega
    · rw [he] at h
      exact Node.mid.inj (num_inj (Nat.add_left_cancel h))
    · have := block_lt m hg (num_lt (mid s)); omega
  rintro (b | ⟨i, b, j⟩ | ⟨i, p⟩ | ⟨x, b⟩ | r) (c | ⟨l, c, k⟩ | ⟨l, q⟩ | ⟨y, c⟩ | s) <;>
    simp only [pos, Prod.mk.injEq, Node.hub.injEq, Node.rail.injEq, Node.pin.injEq,
      Node.site.injEq, Node.mid.injEq, reduceCtorEq]
  all_goals try first | exact fun h => binj h.1 | exact fun h => minj h.1
  all_goals
    (try have := low (place a r))
    (try have := low (place a s))
    (try have := low (x, b))
    (try have := low (y, c))
    (try cases b) <;> (try cases c) <;> (try cases side r) <;> (try cases side s) <;>
      simp <;> omega

private theorem unit_wire (a : Table m n) (e : Wire m n) :
    UnitStep (pos a (ends a e).1) (pos a (ends a e).2) := by
  cases e with
  | tap i p b => cases b <;> simp [UnitStep, ends, pos]
  | link i b j => simp [UnitStep, ends, pos, Nat.add_assoc]
  | exit i j => simp only [ends, pos, UnitStep]; cases odd j <;> simp
  | leg r | spoke r => simp only [ends, pos, UnitStep]; cases side r <;> simp

private def MonotonePair (x y z w : ℕ) := (x ≤ z ∧ y ≤ w) ∨ (z ≤ x ∧ w ≤ y)

private theorem fan_order (a : Table m n) (r s : Port m n) :
    MonotonePair (block m (place a r)) (block m (place a r) + num (mid r))
      (block m (place a s)) (block m (place a s) + num (mid s)) := by
  unfold MonotonePair
  rcases lt_trichotomy (block m (place a r)) (block m (place a s)) with hl | he | hg
  · have := block_lt m hl (num_lt (mid r)); omega
  · omega
  · have := block_lt m hg (num_lt (mid s)); omega

private theorem wire_order (a : Table m n) (e e' : Wire m n) :
    Ordered (pos a (ends a e).1) (pos a (ends a e).2)
      (pos a (ends a e').1) (pos a (ends a e').2) := by
  have hb (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide
  have low (t : Fin n × Bool) : 8 * m ≤ block m t := Nat.le_add_right ..
  rcases e with ⟨i, p, b⟩ | ⟨i, b, j⟩ | ⟨i, j⟩ | r | r <;>
    rcases e' with ⟨l, q, c⟩ | ⟨l, c, k⟩ | ⟨l, k⟩ | s | s <;>
    simp only [Ordered, ends, pos, ne_eq, not_true_eq_false, false_implies, implies_true,
      true_and, Prod.mk.eta]
  all_goals
    (try have := hb b)
    (try have := hb c)
    (try have := hb (odd j))
    (try have := hb (odd k))
    (try have := hb (side r); have := low (place a r))
    (try have := hb (side s); have := low (place a s))
    (try have h := fan_order a r s; unfold MonotonePair at h)
    (try simp only [atPin, Fin.val_mk])
    omega

private noncomputable def draw (a : Table m n) (v : Fin (size m n)) :=
  realPt (pos a ((numbering m n).symm v))

@[simp] private theorem draw_index (a : Table m n) (v : Node m n) :
    draw a (index v) = realPt (pos a v) := by
  change draw a (numbering m n v) = _
  simp [draw]

private theorem along_wire {a : Table m n} {u v : Fin (size m n)} {p : ℝ × ℝ}
    (h : (Graph (build a)).Adj u v) (hp : p ∈ Segment (draw a u) (draw a v)) :
    ∃ e, ({u, v} : Set _) = {index (ends a e).1, index (ends a e).2} ∧
      p ∈ Segment (realPt (pos a (ends a e).1)) (realPt (pos a (ends a e).2)) ∧
      (p = realPt (pos a (ends a e).1) ∨ p = realPt (pos a (ends a e).2) →
        p = draw a u ∨ p = draw a v) := by
  obtain ⟨e, he⟩ := wire_of_adj h
  refine ⟨e, ?_⟩
  unfold edge at he
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [draw_index] at hp ⊢
  · exact ⟨trivial, hp, id⟩
  · rw [MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung.segment_comm] at hp
    exact ⟨Set.pair_comm .., hp, Or.symm⟩

private theorem planar (a : Table m n) : (Graph (build a)).IsPlanar := by
  have hi : Function.Injective (draw a) := by
    intro u v h
    apply (numbering m n).symm.injective
    apply pos_inj a
    simpa [draw, realPt, Prod.ext_iff] using h
  refine .inr ⟨draw a, hi, fun _ _ h => hi.ne h.ne, ?_⟩
  intro u v x y h h' hn p hp
  obtain ⟨e, h₁, hp₁, he⟩ := along_wire h hp.1
  obtain ⟨e', h₂, hp₂, he'⟩ := along_wire h' hp.2
  have hne : ¬(pos a (ends a e).1 = pos a (ends a e').1 ∧
      pos a (ends a e).2 = pos a (ends a e').2) := by
    rintro ⟨hs, ht⟩
    exact hn (by rw [h₁, h₂, pos_inj a hs, pos_inj a ht])
  simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨he (endpoint_only (unit_wire a e) (unit_wire a e') (wire_order a e e') hne hp₁ hp₂),
    he' (endpoint_only (unit_wire a e') (unit_wire a e) (wire_order a e' e)
      (fun h => hne ⟨h.1.symm, h.2.symm⟩) hp₂ hp₁)⟩

private theorem valid (a : Table m n) : WellFormed (build a) := by
  refine ⟨⟨(wires_nodup m n).map ?_, ?_⟩, ?_, planar a⟩
  · intro e e' h
    exact ends_inj a (Prod.ext (num_inj (congrArg Prod.fst h)) (num_inj (congrArg Prod.snd h)))
  · intro p hp
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨num_lt _, num_lt _, num_inj.ne (wire_ne a e), ?_⟩
    intro hr
    obtain ⟨e', _, he⟩ := List.mem_map.mp hr
    exact not_reverse a e' e (num_inj (congrArg Prod.fst he)) (num_inj (congrArg Prod.snd he))
  · intro p hp
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hp
    refine ⟨num_lt _, num_lt _, num_inj.ne ?_⟩
    rcases d with i | (⟨i, j⟩ | ⟨x, b⟩) <;> simp [demand]

/-! ### Exact cover, including repeated triples -/

private def table (i : Input) (h : ExactCoverBy3Sets.WellFormed i) :
    Table i.2.length (3 * i.1) := fun l k =>
  let s := i.2.get l
  have hw := h s (List.get_mem _ _)
  have hk : k.val < s.length := hw.1.symm ▸ k.isLt
  ⟨s[k.val], hw.2.2 _ (List.getElem_mem hk)⟩

private theorem at_table {i : Input} (h : ExactCoverBy3Sets.WellFormed i)
    (l : Fin i.2.length) (k : Fin 3) :
    (table i h l k).val = (i.2.getD l.val []).getD k.val 0 := by
  rw [List.getD_eq_getElem _ _ l.isLt, List.getD_eq_getElem _ _
    (show k.val < i.2[l.val].length by rw [(h _ (List.getElem_mem _)).1]; exact k.isLt)]
  rfl

private theorem cover_iff {i : Input} (h : ExactCoverBy3Sets.WellFormed i) :
    ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i ↔ Cover (table i h) := by
  classical
  have mem (l : Fin i.2.length) (x : Fin (3 * i.1)) :
      x.val ∈ i.2.get l ↔ ∃ k, table i h l k = x := by
    have hw := h _ (i.2.get_mem l)
    constructor
    · intro hx
      obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hx
      exact ⟨⟨k, by omega⟩, Fin.ext he⟩
    · rintro ⟨k, rfl⟩
      exact List.getElem_mem _
  have inj (l : Fin i.2.length) : Function.Injective (table i h l) := by
    intro u v huv
    have hw := h _ (i.2.get_mem l)
    have hu : u.val < (i.2.get l).length := by omega
    have hv : v.val < (i.2.get l).length := by omega
    exact Fin.ext ((hw.2.1.getElem_inj_iff (hi := hu) (hj := hv)).mp (congrArg Fin.val huv))
  constructor
  · rintro ⟨sub, hsub, hc⟩
    -- Uniqueness in the source is by list value, not occurrence. Choose one representative.
    have rep (s : {s // s ∈ sub}) : ∃ l, i.2.get l = s.val :=
      List.mem_iff_get.mp (hsub.subset s.property)
    choose ix hi using rep
    refine ⟨fun l => decide (∃ s, ix s = l), fun x => ?_⟩
    obtain ⟨s, ⟨hs, hx⟩, hu⟩ := hc x.val x.isLt
    let t : {s // s ∈ sub} := ⟨s, hs⟩
    obtain ⟨k, hk⟩ := (mem (ix t) x).mp (by rw [hi]; exact hx)
    refine ⟨(ix t, k), ⟨decide_eq_true ⟨t, rfl⟩, hk⟩, ?_⟩
    rintro ⟨l, v⟩ ⟨hl, hv⟩
    obtain ⟨w, hw⟩ : ∃ w, ix w = l := of_decide_eq_true hl
    subst l
    have he : w = t := Subtype.ext (hu w.val ⟨w.property, by
      rw [← hi w]; exact (mem _ x).mpr ⟨v, hv⟩⟩)
    subst w
    exact Prod.ext rfl (inj _ (hv.trans hk.symm))
  · rintro ⟨pick, hc⟩
    let sub := ((List.finRange i.2.length).filter pick).map i.2.get
    have hs : sub.Sublist i.2 := by
      have := List.filter_sublist (l := List.finRange i.2.length) (p := pick) |>.map i.2.get
      rwa [List.map_get_finRange] at this
    refine ⟨sub, hs, fun x hx => ?_⟩
    obtain ⟨⟨l, k⟩, ⟨hl, hk⟩, hu⟩ := hc ⟨x, hx⟩
    refine ⟨i.2.get l, ⟨List.mem_map.mpr ⟨l, List.mem_filter.mpr ⟨List.mem_finRange _, hl⟩, rfl⟩,
      (mem _ ⟨x, hx⟩).mpr ⟨k, hk⟩⟩, ?_⟩
    rintro s ⟨hs', hx'⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hs'
    obtain ⟨u, hu'⟩ := (mem v ⟨x, hx⟩).mp hx'
    exact congrArg i.2.get (congrArg Prod.fst (hu (v, u) ⟨(List.mem_filter.mp hv).2, hu'⟩))

private theorem bound {i : Input} (h : ExactCoverBy3Sets.WellFormed i)
    (hc : ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i) : i.1 ≤ i.2.length := by
  obtain ⟨_, hp⟩ := (cover_iff h).mp hc
  have hsurj : Function.Surjective (fun p : Fin i.2.length × Fin 3 => table i h p.1 p.2) := by
    intro x
    obtain ⟨p, ⟨_, he⟩, _⟩ := hp x
    exact ⟨p, he⟩
  have := Fintype.card_le_of_surjective _ hsurj
  simp at this
  omega

private def good (i : Input) : Bool :=
  !decide (i.2.length < i.1) && i.2.all fun s =>
    decide (s.length = 3) && decide s.Nodup && s.all fun x => decide (x < 3 * i.1)

private theorem good_iff (i : Input) :
    good i = true ↔ i.1 ≤ i.2.length ∧ ExactCoverBy3Sets.WellFormed i := by
  simp [good, ExactCoverBy3Sets.WellFormed, and_assoc]

private def noInstance : DisjointConnectingPathsInstance := (0, [], [(0, 0)])

private def reduce (i : Input) :=
  if h : good i = true then build (table i ((good_iff i).mp h).2) else noInstance

private theorem correct (i : Input) :
    (ExactCoverBy3Sets.WellFormed i ∧ ExactCoverBy3Sets.ExactCoverBy3SetsFeasible i) ↔
      (WellFormed (reduce i) ∧ EdgeDisjointPathsPlanarFeasible (reduce i)) := by
  unfold reduce
  split
  · rename_i hg
    have hw := ((good_iff i).mp hg).2
    rw [and_iff_right hw, and_iff_right (valid _), cover_iff hw]
    exact ⟨fun h => (route_cover h).elim paths_of_routing,
      fun h => (routing_of_paths h).elim read_cover⟩
  · rename_i hg
    exact iff_of_false (fun h => hg ((good_iff i).mpr ⟨bound h.1 h.2, h.1⟩))
      (fun h => (h.1.2.1 (0, 0) (by simp [noInstance])).2.2 rfl)

/-! ### Polynomial-time generation on the canonical encoding -/

open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private theorem rawAll {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw fun r : α × β => p r.1 r.2) : PolyRaw fun x => (l x).all (p x) := by
  have h := PolyRaw.listFlatMap (f := fun x b => if p x b then [] else [true]) hl
    (PolyRaw.ite hp PolyRaw.nil (PolyRaw.const [true]))
  refine (((h.comp PolyRaw.length).pair (PolyRaw.const 0)).comp PolyRaw.natEq).congr fun i => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.length_eq_zero_iff]
  simp [List.flatMap_eq_nil_iff]

private theorem rawGet {α : Type} [BitstringEncoding α] (d : α) :
    PolyRaw fun p : List α × ℕ => p.1.getD p.2 d := by
  have h : PolyRaw (fun l : List α => (l ++ [d]).headD d) := by
    have ht := PolyRaw.append (PolyRaw.id (α := List α)) (PolyRaw.const [d])
    obtain ⟨F, hF, h⟩ := ht
    refine ⟨fun x => firstFrame (F x), IsPolyTime.comp hF polyFirstFrame, fun l => ?_⟩
    dsimp only
    rw [h]
    cases l <;> simp [PolyRaw.encode_cons]
  refine (PolyRaw.dropTakeOne.comp h).congr fun p => ?_
  simp [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_take]

private theorem rawGood : PolyRaw good := by
  have hn : PolyRaw (fun s : List ℕ => decide s.Nodup) := by
    have enc : PolyRaw (fun s : List ℕ => bitEncode s) := ⟨bitEncode, polyEncode, fun _ => rfl⟩
    exact (enc.comp (PolyRaw.of_bits (BanksWinner.polyNodupRaw true polyId))).congr
      fun s => BanksWinner.nodupRaw_nat (bitDecode_bitEncode s)
  have ht : PolyRaw (fun i : Input => decide (i.2.length < i.1)) :=
    ((PolyRaw.snd.comp PolyRaw.length).pair PolyRaw.fst).comp PolyRaw.natLt
  unfold good
  apply PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (fun b _ => !b) ht ht)
  apply rawAll PolyRaw.snd
  apply PolyRaw.boolOp (· && ·)
  · exact PolyRaw.boolOp (· && ·)
      (((PolyRaw.snd.comp PolyRaw.length).pair (PolyRaw.const 3)).comp PolyRaw.natEq)
      (PolyRaw.snd.comp hn)
  · apply rawAll PolyRaw.snd
    exact (PolyRaw.snd.pair (PolyRaw.natMul (PolyRaw.const 3)
      (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst)))).comp PolyRaw.natLt

-- Only the values on well-formed, size-checked inputs matter inside the accepting branch.
private abbrev Checked (i : Input) (h : good i = true) := table i ((good_iff i).mp h).2

private def Emits {β : Type} [BitstringEncoding β] (f : (i : Input) → good i = true → β) : Prop :=
  ∃ g, PolyRaw g ∧ ∀ i h, g i = f i h

private abbrev Arcs := List (ℕ × ℕ)

private theorem emit_append {f g : (i : Input) → good i = true → Arcs}
    (hf : Emits f) (hg : Emits g) : Emits fun i h => f i h ++ g i h := by
  obtain ⟨F, hF, h₁⟩ := hf
  obtain ⟨G, hG, h₂⟩ := hg
  exact ⟨_, hF.append hG, fun i h => by rw [h₁ i h, h₂ i h]⟩

private theorem switch_range : Emits fun i _ => List.range i.2.length :=
  ⟨_, PolyRaw.snd.comp PolyRaw.rangeLength, fun _ _ => rfl⟩

private theorem fan_range : Emits fun i _ => List.range (3 * i.1) := by
  have hc := PolyRaw.ite rawGood (PolyRaw.natMul (PolyRaw.const 3) PolyRaw.fst) (PolyRaw.const 0)
  refine ⟨_, hc.range (Polynomial.C 3 * Polynomial.X) ?_, fun i h => by simp [h]⟩
  intro i
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  split
  · rename_i h
    have h1 := ((good_iff i).mp h).1
    have h2 := PolyRaw.length_le_encode_list i.2
    rw [PolyRaw.encode_prod, List.length_append]
    omega
  · exact Nat.zero_le _

-- A fixed list of local edge types is repeated over a bounded range. The type of local
-- indices need not itself carry a bit encoding.
private theorem emit_block {α : Type} {N : Input → ℕ} (hn : Emits fun i _ => List.range (N i))
    (l : List α) {f : (i : Input) → good i = true → Fin (N i) × α → ℕ × ℕ}
    (hf : ∀ x, ∃ g : Input × ℕ → ℕ × ℕ, PolyRaw g ∧
      ∀ i h (j : Fin (N i)), g (i, j.val) = f i h (j, x)) :
    Emits fun i h => (List.finRange (N i) ×ˢ l).map (f i h) := by
  have inner : ∃ g : Input × ℕ → Arcs, PolyRaw g ∧
      ∀ i h (j : Fin (N i)), g (i, j.val) = l.map fun x => f i h (j, x) := by
    induction l with
    | nil => exact ⟨_, PolyRaw.nil, fun _ _ _ => rfl⟩
    | cons x l ih =>
      obtain ⟨G, hG, he⟩ := ih
      obtain ⟨g, hg, hx⟩ := hf x
      exact ⟨_, hg.cons hG, fun i h j => by rw [List.map_cons, hx i h j, he i h j]⟩
  obtain ⟨g, hg, he⟩ := inner
  obtain ⟨ns, hns, hs⟩ := hn
  refine ⟨_, PolyRaw.listFlatMap (f := fun i j => g (i, j)) hns hg, fun i h => ?_⟩
  have hr : List.range (N i) = (List.finRange (N i)).map Fin.val :=
    List.ext_getElem (by simp) (fun j hj _ => by simp)
  rw [hs i h]
  dsimp only
  rw [hr, List.flatMap_map]
  change _ = (List.flatMap (fun j => l.map (Prod.mk j)) (List.finRange (N i))).map _
  rw [List.map_flatMap]
  congr 1
  funext j
  rw [he i h j, List.map_map]
  rfl

private abbrev Cursor := Input × ℕ

private theorem rawBase : PolyRaw (fun p : Cursor => 2 + 26 * p.2) :=
  PolyRaw.natAdd (PolyRaw.const 2) (PolyRaw.natMul (PolyRaw.const 26) PolyRaw.snd)

private theorem rawLocal (c k : ℕ) : PolyRaw (fun p : Cursor => 2 + 26 * p.2 + c + k) :=
  (rawBase.natAdd (PolyRaw.const c)).natAdd (PolyRaw.const k)

private theorem rawSite {x : Cursor → ℕ} (hx : PolyRaw x) (b : Bool) :
    PolyRaw (fun p => 2 + 26 * p.1.2.length + 4 * x p + b.toNat) :=
  ((PolyRaw.natAdd (PolyRaw.const 2) (PolyRaw.natMul (PolyRaw.const 26)
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length)))).natAdd
    (PolyRaw.natMul (PolyRaw.const 4) hx)).natAdd (PolyRaw.const b.toNat)

private theorem rawTip (b : Bool) :
    PolyRaw (fun p : Cursor => 2 + 26 * p.1.2.length + 4 * p.2 + 2 + b.toNat) :=
  ((PolyRaw.natAdd (PolyRaw.const 2) (PolyRaw.natMul (PolyRaw.const 26)
    (PolyRaw.fst.comp (PolyRaw.snd.comp PolyRaw.length)))).natAdd
    (PolyRaw.natMul (PolyRaw.const 4) PolyRaw.snd)).natAdd (PolyRaw.const 2) |>.natAdd
      (PolyRaw.const b.toNat)

private theorem rawEntry (k : Fin 3) :
    PolyRaw (fun p : Cursor => (p.1.2.getD p.2 []).getD k.val 0) :=
  ((((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd).comp (rawGet [])).pair
    (PolyRaw.const k.val)).comp (rawGet 0)

private theorem emit_edges : Emits fun i h => (build (Checked i h)).2.1 := by
  simp only [wires, ports, List.map_append, List.map_map]
  refine emit_append (emit_append (emit_append (emit_append ?_ ?_) ?_) (emit_append ?_ ?_))
    (emit_append ?_ ?_)
  · apply emit_block switch_range
    rintro ⟨p, b⟩
    exact ⟨_, (rawLocal 12 p.val).pair (rawLocal (6 * b.toNat) (atPin p).val), fun _ _ _ => rfl⟩
  · apply emit_block switch_range
    rintro ⟨b, j⟩
    exact ⟨_, (rawLocal (6 * b.toNat) j.val).pair (rawLocal (6 * b.toNat) j.succ.val),
      fun _ _ _ => rfl⟩
  · apply emit_block switch_range
    intro j
    exact ⟨_, (rawLocal (6 * (odd j).toNat) (col (half j) false).val).pair
      (PolyRaw.const (odd j).toNat), fun _ _ _ => rfl⟩
  · apply emit_block switch_range
    intro j
    refine ⟨_, (rawSite (rawEntry (half j)) (odd j)).pair (rawLocal 20 j.val), fun i h l => ?_⟩
    simp only [Function.comp_apply, ends, pairNum, num, place, Checked, at_table]
  · apply emit_block fan_range
    intro b
    exact ⟨_, (rawSite PolyRaw.snd b).pair (rawTip b), fun _ _ _ => rfl⟩
  · apply emit_block switch_range
    intro j
    exact ⟨_, (rawLocal 20 j.val).pair (PolyRaw.const (odd j).toNat), fun _ _ _ => rfl⟩
  · apply emit_block fan_range
    intro b
    exact ⟨_, (rawTip b).pair (PolyRaw.const (!b).toNat), fun _ _ _ => rfl⟩

private theorem emit_demands : Emits fun i h => (build (Checked i h)).2.2 := by
  simp only [requests, ports, List.map_append, List.map_map]
  refine emit_append ?_ (emit_append ?_ ?_)
  · refine ⟨_, PolyRaw.listMap (h := fun i : Input => List.range i.2.length)
      (f := fun _ j => (2 + 26 * j + 12 + 0, 2 + 26 * j + 12 + 7))
      (PolyRaw.snd.comp PolyRaw.rangeLength) ((rawLocal 12 0).pair (rawLocal 12 7)), fun i h => ?_⟩
    have hr : List.range i.2.length = (List.finRange i.2.length).map Fin.val :=
      List.ext_getElem (by simp) (fun j hj _ => by simp)
    rw [hr, List.map_map]
    rfl
  · apply emit_block switch_range
    intro j
    refine ⟨_, (rawLocal 12 (socket j).val).pair (rawSite (rawEntry (half j)) (odd j)),
      fun i h l => ?_⟩
    simp only [Function.comp_apply, demand, pairNum, num, Checked, at_table]
  · apply emit_block fan_range
    intro b
    exact ⟨_, (PolyRaw.const b.toNat).pair (rawSite PolyRaw.snd b), fun _ _ _ => rfl⟩

private theorem rawReduce : PolyRaw reduce := by
  obtain ⟨E, hE, he⟩ := emit_edges
  obtain ⟨D, hD, hd⟩ := emit_demands
  have hs : PolyRaw (fun i : Input => size i.2.length (3 * i.1)) :=
    (PolyRaw.natAdd (PolyRaw.const 2) (PolyRaw.natMul (PolyRaw.const 26)
      (PolyRaw.snd.comp PolyRaw.length))).natAdd
      (PolyRaw.natMul (PolyRaw.const 4) (PolyRaw.natMul (PolyRaw.const 3) PolyRaw.fst))
  refine (PolyRaw.ite rawGood (hs.pair (hE.pair hD)) (PolyRaw.const noInstance)).congr fun i => ?_
  by_cases h : good i = true
  · rw [ite_eq_left h, he i h, hd i h, reduce, dite_eq_left h]
  · simp [reduce, h]

/-- **SAT reduces to EDGE-DISJOINT PATHS in planar graphs.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Middendorf and Pfeiffer (1993); Garey and Johnson (1979),
[ND40] (vertex-disjoint version). -/
public theorem satDec_polyManyOneRed_edgeDisjointPathsPlanar :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec edgeDisjointPathsPlanarDec := by
  refine Cslib.Complexity.PolyManyOneRed.trans
    ExactCoverBy3Sets.satDec_polyManyOneRed_exactCoverBy3Sets
    ⟨fun x => bitEncode ((bitDecode (α := Input) x).elim noInstance reduce),
      (PolyRaw.decodeElim
        (polyCanonical_prod polyCanonical_nat
          (polyCanonical_list (polyCanonical_list polyCanonical_nat)))
        (polyDecodable_prod polyDecodable_nat
          (polyDecodable_list (polyDecodable_list polyDecodable_nat)))
        rawReduce noInstance).comp polyEncode, fun x => ?_⟩
  cases hx : bitDecode (α := Input) x with
  | none =>
    simp [ExactCoverBy3Sets.exactCoverBy3SetsDec, edgeDisjointPathsPlanarDec, hx,
      bitDecode_bitEncode, noInstance, WellFormed]
  | some i =>
    simp only [ExactCoverBy3Sets.exactCoverBy3SetsDec, edgeDisjointPathsPlanarDec, hx,
      Option.elim_some, bitDecode_bitEncode]
    exact decide_eq_decide.mpr (correct i)

end MetaMathlibExt.Complexity.NPComplete.EdgeDisjointPathsPlanar
