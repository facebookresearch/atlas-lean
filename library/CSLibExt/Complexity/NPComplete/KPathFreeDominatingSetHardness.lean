/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.KPathFreeDominatingSetDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.SatVerifierSpec
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Fin.Tuple.Basic

/-!
# SAT reduces to k-path-free domination

We translate the edge list emitted by the reduction to three-coloring. An odd cycle of
completely joined blocks raises the minimum forced path size by one. On an even cycle of
blocks forcing `k - 1` vertices, a `k`-path-free dominating set must alternate. Such cycles
encode color choices, with separate blocks forcing `k` vertices for the clauses.

Each edge expands to a fixed list of arc templates. Binary names share the variable cycles
between occurrences. The final conversion removes duplicate arcs; unused names are isolated.
-/

namespace MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet

open Kernel (KernelInstance Graph WellFormed)
open Cslib.Complexity.Karp
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

noncomputable section

/-! ### Blocks with a prescribed minimum path size -/

private def Dom {V : Type} (R : V → V → Prop) (S : V → Prop) : Prop :=
  ∀ y, ¬ S y → ∃ x, S x ∧ R x y

private def Chain {V : Type} (R : V → V → Prop) (S : V → Prop) (n : ℕ) : Prop :=
  ∃ p : Fin n → V, Function.Injective p ∧ (∀ i, S (p i)) ∧
    ∀ i j, i.val + 1 = j.val → R (p i) (p j)

private theorem Chain.map {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
    {S : W → Prop} {n : ℕ} {f : V → W} (h : Chain R (S ∘ f) n)
    (hi : Function.Injective f) (he : ∀ x y, R x y → T (f x) (f y)) : Chain T S n := by
  obtain ⟨p, hp, hs, ha⟩ := h
  exact ⟨f ∘ p, hi.comp hp, hs, fun i j e => he _ _ (ha i j e)⟩

private structure Block (r : ℕ) where
  V : Type
  fin : Finite V
  pt : V
  arc : V → V → Prop
  loopless : ∀ x, ¬ arc x x
  force : ∀ S, Dom arc S → Chain arc S r
  pick : V → Prop
  dom : Dom arc pick
  rank : V → ℕ
  bound : ∀ v, rank v < r
  inc : ∀ x y, pick x → pick y → arc x y → rank x < rank y

attribute [local instance] Block.fin

private def nextTo {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)

private def ringArc {r n : ℕ} (B : Block r) (x y : Fin n × B.V) : Prop :=
  nextTo x.1 y.1 ∨ (x.1 = y.1 ∧ B.arc x.2 y.2)

private theorem ring_irrefl {r n : ℕ} (B : Block r) (hn : 2 ≤ n) (x : Fin n × B.V) :
    ¬ ringArc B x x := by
  rintro (h | ⟨_, h⟩)
  · unfold nextTo at h
    omega
  · exact B.loopless _ h

private def used {r n : ℕ} {B : Block r} (S : Fin n × B.V → Prop) (i : Fin n) : Prop :=
  ∃ x, S (i, x)

-- Without an occupied predecessor, this copy must dominate itself.
private theorem inside {r n : ℕ} (B : Block r) {S : Fin n × B.V → Prop}
    (hd : Dom (ringArc B) S) {i j : Fin n} (hij : nextTo i j) (hi : ¬ used S i) :
    Dom B.arc (fun x => S (j, x)) := by
  intro y hy
  obtain ⟨⟨a, x⟩, hx, ha | ⟨ha, ht⟩⟩ := hd (j, y) hy
  · have eq : a = i := by
      change nextTo a j at ha
      unfold nextTo at *
      omega
    subst a
    exact (hi ⟨x, hx⟩).elim
  · change a = j at ha
    subst a
    exact ⟨x, hx, ht⟩

private theorem extend_chain {r n : ℕ} (B : Block r) (hn : 2 ≤ n)
    {S : Fin n × B.V → Prop} {j l : Fin n} (hjl : nextTo j l)
    (hd : Dom B.arc (fun x => S (j, x))) (hl : used S l) : Chain (ringArc B) S (r + 1) := by
  obtain ⟨p, hp, hs, ha⟩ := B.force _ hd
  obtain ⟨y, hy⟩ := hl
  let q : Fin r → Fin n × B.V := fun i => (j, p i)
  have ne : j ≠ l := by unfold nextTo at hjl; omega
  have qi : Function.Injective q := fun _ _ h => hp (congrArg Prod.snd h)
  refine ⟨Fin.snoc q (l, y), Fin.snoc_injective_of_injective qi ?_, ?_, ?_⟩
  · simp [Set.mem_range, q, ne]
  · intro i
    cases i using Fin.lastCases with
    | last => simpa using hy
    | cast i => simpa [q] using hs i
  · intro a b hab
    cases a using Fin.lastCases with
    | last => simp at hab; omega
    | cast a =>
      rw [Fin.snoc_castSucc]
      cases b using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact Or.inl hjl
      | cast b => rw [Fin.snoc_castSucc]; exact Or.inr ⟨rfl, ha a b hab⟩

-- A predicate closed under moving forward around the ring holds everywhere once it holds
-- anywhere. First propagate to the last position, then wrap to zero.
private theorem propagate {n : ℕ} (P : Fin n → Prop)
    (h : ∀ i j, nextTo i j → P i → P j) (i : Fin n) (hi : P i) (j : Fin n) : P j := by
  have run (a : Fin n) (ha : P a) (b : ℕ) (hb : b < n) (hle : a.val ≤ b) : P ⟨b, hb⟩ := by
    induction b, hle using Nat.le_induction with
    | base => exact ha
    | succ b _ ih => exact h ⟨b, by omega⟩ _ (Or.inl rfl) (ih (by omega))
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have last := run i hi (n - 1) (by omega) (by omega)
  have zero := h ⟨n - 1, by omega⟩ ⟨0, hn⟩ (Or.inr ⟨by simp; omega, rfl⟩) last
  exact run _ zero j.val j.isLt (Nat.zero_le _)

private theorem alternate {r n : ℕ} (B : Block r) (hr : 1 ≤ r) (hn : r + 1 ≤ n)
    {S : Fin n × B.V → Prop} (hd : Dom (ringArc B) S) (hf : ¬ Chain (ringArc B) S (r + 1))
    (i j : Fin n) (hij : nextTo i j) : used S j ↔ ¬ used S i := by
  classical
  have empty : ∃ a, ¬ used S a := by
    by_contra! h
    choose p hp using h
    let f : Fin (r + 1) → Fin n := Fin.castLE hn
    exact hf ⟨fun a => (f a, p (f a)), fun a b e => Fin.ext (congrArg
      (fun z : Fin n × B.V => z.1.val) e), fun a => hp (f a), fun _ _ e => Or.inl (Or.inl e)⟩
  obtain ⟨a, ha⟩ := empty
  let P := fun b => used S b → ∀ c, nextTo b c → ¬ used S c
  have step : ∀ b c, nextTo b c → P b → P c := by
    intro b c e hb hc d f hd'
    have nb : ¬ used S b := fun h => hb h c e hc
    exact hf (extend_chain B (by omega) f (inside B hd e nb) hd')
  constructor
  · intro hj hi
    exact propagate P step a (fun h => (ha h).elim) i hi j hij hj
  · intro hi
    by_contra hj
    obtain ⟨x, hx, _⟩ := inside B hd hij hi B.pt (fun h => hj ⟨_, h⟩)
    exact hj ⟨x, hx⟩

private theorem parity {n : ℕ} (P : Fin n → Prop) (hn : 0 < n)
    (h : ∀ i j, nextTo i j → (P j ↔ ¬ P i)) (i : Fin n) :
    P i ↔ (P ⟨0, hn⟩ ↔ i.val % 2 = 0) := by
  obtain _ | n := n
  · omega
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [h _ _ (Or.inl (show i.castSucc.val + 1 = i.succ.val from rfl)), ih]
    have : i.succ.val % 2 = 0 ↔ ¬ i.castSucc.val % 2 = 0 := by simp; omega
    tauto

-- An odd ring forces one more vertex. To attain the bound, use alternate copies except
-- for the wraparound, where copy zero contributes just one final vertex.
private def raise {r : ℕ} (B : Block r) (hr : 1 ≤ r) : Block (r + 1) where
  V := Fin (2 * r + 1) × B.V
  fin := inferInstance
  pt := (0, B.pt)
  arc := ringArc B
  loopless := ring_irrefl B (by omega)
  force := by
    intro S hd
    by_contra hf
    have h := alternate B hr (show r + 1 ≤ 2 * r + 1 by omega) hd hf
    have he := parity (used S) (by omega) h (Fin.last (2 * r))
    have hw := h (Fin.last (2 * r)) 0 (Or.inr ⟨rfl, rfl⟩)
    simp only [Fin.val_last, Nat.mul_mod_right, iff_true] at he
    exact iff_not_self (he.trans hw)
  pick x := if x.1.val = 0 then x.2 = B.pt else x.1.val % 2 = 0 ∧ B.pick x.2
  dom := by
    intro x hx
    obtain ⟨v, hv⟩ : ∃ v, B.pick v := by
      by_cases h : B.pick B.pt
      · exact ⟨_, h⟩
      · obtain ⟨v, hv, _⟩ := B.dom _ h; exact ⟨v, hv⟩
    by_cases hz : x.1.val = 0
    · exact ⟨(Fin.last (2 * r), v), by simp [show 2 * r ≠ 0 by omega, hv],
        Or.inl (Or.inr ⟨rfl, hz⟩)⟩
    by_cases he : x.1.val % 2 = 0
    · obtain ⟨w, hw, ha⟩ := B.dom x.2 (by simpa [hz, he] using hx)
      exact ⟨(x.1, w), by simp [hz, he, hw], Or.inr ⟨rfl, ha⟩⟩
    by_cases ho : x.1.val = 1
    · exact ⟨(0, B.pt), by simp, Or.inl (Or.inl ho.symm)⟩
    · exact ⟨(⟨x.1.val - 1, by omega⟩, v), by simp [show x.1.val - 1 ≠ 0 by omega,
        show (x.1.val - 1) % 2 = 0 by omega, hv], Or.inl (Or.inl (by simp; omega))⟩
  rank x := if x.1.val = 0 then r else B.rank x.2
  bound x := by split <;> have := B.bound x.2 <;> omega
  inc := by
    intro x y hx hy ha
    split_ifs at hx hy ⊢ <;> rcases ha with h | ⟨h, e⟩
    all_goals try unfold nextTo at h; have := B.bound x.2; omega
    all_goals try omega
    · exact (B.loopless _ (hx ▸ hy ▸ e)).elim
    · exact B.inc _ _ hx.2 hy.2 e

private theorem blocks_exist (r : ℕ) (hr : 1 ≤ r) : Nonempty (Block r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨⟨Unit, inferInstance, (), fun _ _ => False, fun _ h => h, ?_,
      fun _ => True, fun _ h => (h trivial).elim, fun _ => 0, fun _ => by decide,
      fun _ _ _ _ h => h.elim⟩⟩
    intro S hd
    have h : S () := by
      by_contra h
      obtain ⟨_, _, f⟩ := hd () h
      exact f
    exact ⟨fun _ => (), fun _ _ _ => Subsingleton.elim _ _, fun _ => h, fun i j e => by omega⟩
  | succ r hr ih => exact ⟨raise (Classical.choice ih) hr⟩

/-! ### One Boolean variable per vertex and color -/

private abbrev Edge := ℕ × ℕ
private abbrev Clause := Bool ⊕ Fin 3

private def side {α : Type} (e : α × α) (b : Bool) : α := if b then e.1 else e.2

private def active (es : List Edge) (u : ℕ) : Prop := ∃ e ∈ es, ∃ b, side e b = u

variable {r : ℕ} (B : Block r) (D : Block (r + 1))

private abbrev Wheel := Fin (2 * (r + 1)) × B.V
private abbrev Site (α : Type) := (α × Fin 3 × Wheel B) ⊕ ((α × α) × Clause × D.V)

-- Positive clauses require some color at an endpoint. A negative clause for color c
-- requires that one of the two endpoints does not use c.
private def fires (b : Bool) (c : Fin 3) (i : ℕ) : Clause → Prop
  | .inl a => b = a ∧ i = 0
  | .inr d => c = d ∧ i = 1

private inductive Arc (es : List Edge) : Site B D ℕ → Site B D ℕ → Prop
  | wheel {u c x y} : active es u → ringArc B x y → Arc es (.inl (u, c, x)) (.inl (u, c, y))
  | test {e t x y} : e ∈ es → D.arc x y → Arc es (.inr (e, t, x)) (.inr (e, t, y))
  | link {e b c x t y} : e ∈ es → fires b c x.1.val t →
      Arc es (.inl (side e b, c, x)) (.inr (e, t, y))

private theorem arc_irrefl (es : List Edge) (x : Site B D ℕ) : ¬ Arc B D es x x := by
  intro h
  cases h with
  | wheel _ h => exact ring_irrefl B (by omega) _ h
  | test _ h => exact D.loopless _ h

private def Sol {V : Type} (R : V → V → Prop) (k : ℕ) : Prop :=
  ∃ S, Dom R S ∧ ¬ Chain R S k

private theorem ranked {V : Type} {R : V → V → Prop} {S : V → Prop} (hd : Dom R S)
    (f : V → ℕ) (hb : ∀ x, f x < r) (ha : ∀ x y, S x → S y → R x y → f x < f y) :
    Sol R (r + 1) := by
  refine ⟨S, hd, ?_⟩
  rintro ⟨p, _, hs, he⟩
  have aux (i : Fin (r + 1)) : i.val ≤ f (p i) := by
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have := ha _ _ (hs i.castSucc) (hs i.succ) (he _ _ rfl)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih this)
  exact (hb _).not_ge (aux (Fin.last r))

private theorem from_coloring (hr : 1 ≤ r) {es : List Edge} (c : ℕ → Fin 3)
    (hc : ColProper c es) : Sol (Arc B D es) (r + 1) := by
  classical
  let S : Site B D ℕ → Prop
    | .inl (u, d, i, v) => ¬ active es u ∨ ((c u = d ↔ i.val % 2 = 0) ∧ B.pick v)
    | .inr (e, _, _) => e ∉ es
  let f : Site B D ℕ → ℕ
    | .inl (_, _, _, v) => B.rank v
    | .inr _ => 0
  obtain ⟨w, hw⟩ : ∃ w, B.pick w := by
    by_cases h : B.pick B.pt
    · exact ⟨_, h⟩
    · obtain ⟨v, hv, _⟩ := B.dom _ h; exact ⟨v, hv⟩
  refine ranked (S := S) ?_ f ?_ ?_
  · rintro (⟨u, d, i, v⟩ | ⟨e, t, v⟩) hy
    · change ¬ (¬ active es u ∨ _) at hy
      have hu := not_not.mp (not_or.mp hy).1
      by_cases hi : c u = d ↔ i.val % 2 = 0
      · obtain ⟨z, hz, he⟩ := B.dom v (fun h => hy (Or.inr ⟨hi, h⟩))
        exact ⟨.inl (u, d, i, z), Or.inr ⟨hi, hz⟩, .wheel hu (Or.inr ⟨rfl, he⟩)⟩
      · obtain ⟨j, hj⟩ : ∃ j, nextTo j i := by
          by_cases hz : i.val = 0
          · exact ⟨⟨2 * r + 1, by omega⟩, Or.inr ⟨by simp; omega, hz⟩⟩
          · exact ⟨⟨i.val - 1, by omega⟩, Or.inl (by simp; omega)⟩
        have opp : j.val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by unfold nextTo at hj; omega
        exact ⟨.inl (u, d, j, w), Or.inr ⟨by tauto, hw⟩, .wheel hu (Or.inl hj)⟩
    · have he : e ∈ es := not_not.mp hy
      cases t with
      | inl b =>
        exact ⟨.inl (side e b, c (side e b), 0, w), Or.inr ⟨by simp, hw⟩,
          .link (b := b) he ⟨rfl, rfl⟩⟩
      | inr d =>
        obtain ⟨b, hb⟩ : ∃ b, c (side e b) ≠ d := by
          by_cases h : c e.1 = d
          · exact ⟨false, fun h' => hc e he (h.trans h'.symm)⟩
          · exact ⟨true, h⟩
        exact ⟨.inl (side e b, d, ⟨1, by omega⟩, w), Or.inr ⟨by simp [hb], hw⟩,
          .link (b := b) he ⟨rfl, rfl⟩⟩
  · rintro (⟨_, _, _, v⟩ | _) <;> [exact B.bound v; exact hr]
  · intro x y hx hy h
    cases h with
    | test he _ => exact (hy he).elim
    | link he _ => exact (hy he).elim
    | @wheel u d x y hu h =>
      obtain ⟨hi, hv⟩ := Or.resolve_left hx (not_not.mpr hu)
      obtain ⟨hj, hw'⟩ := Or.resolve_left hy (not_not.mpr hu)
      rcases h with h | ⟨_, h⟩
      · have := hi.symm.trans hj
        unfold nextTo at h
        omega
      · exact B.inc _ _ hv hw' h

private theorem to_coloring (hr : 1 ≤ r) {es : List Edge} (h : Sol (Arc B D es) (r + 1)) :
    ∃ c, ColProper c es := by
  classical
  obtain ⟨S, hd, hf⟩ := h
  let W (u : ℕ) (c : Fin 3) (z : Wheel B) := S (.inl (u, c, z))
  let yes (u : ℕ) (c : Fin 3) := used (W u c) 0
  have flip (u : ℕ) (c : Fin 3) (hu : active es u) :
      used (W u c) ⟨1, by omega⟩ ↔ ¬ yes u c := by
    have dom : Dom (ringArc B) (W u c) := by
      intro y hy
      obtain ⟨x, hx, ha⟩ := hd (.inl (u, c, y)) hy
      cases ha with
      | wheel _ ha => exact ⟨_, hx, ha⟩
    refine alternate B hr (by omega) dom ?_ 0 _ (Or.inl rfl)
    intro hp
    exact hf (Chain.map (f := fun z => Sum.inl (u, c, z)) hp
      (by intro a b e; simpa using e) (fun _ _ h => .wheel hu h))
  have sat (e : Edge) (he : e ∈ es) (t : Clause) :
      ∃ b c, ∃ x : Wheel B, W (side e b) c x ∧ fires b c x.1.val t := by
    by_contra hn
    let g : D.V → Site B D ℕ := fun x => .inr (e, t, x)
    have dom : Dom D.arc (S ∘ g) := by
      intro y hy
      obtain ⟨x, hx, ha⟩ := hd (.inr (e, t, y)) hy
      cases ha with
      | test _ ha => exact ⟨_, hx, ha⟩
      | link _ ha => exact (hn ⟨_, _, _, hx, ha⟩).elim
    exact hf ((D.force _ dom).map (by intro a b eq; simpa [g] using eq)
      (fun _ _ h => .test he h))
  have pos (u : ℕ) (hu : active es u) : ∃ c, yes u c := by
    obtain ⟨e, he, a, rfl⟩ := hu
    obtain ⟨b, c, ⟨i, v⟩, hw, hab, hi⟩ := sat e he (.inl a)
    subst b
    have : i = 0 := Fin.ext hi
    subst i
    exact ⟨c, v, hw⟩
  let color (u : ℕ) := if h : active es u then Classical.choose (pos u h) else 0
  have ok (u : ℕ) (hu : active es u) : yes u (color u) := by
    simp only [color, dite_eq_left hu]
    exact Classical.choose_spec (pos u hu)
  refine ⟨color, ?_⟩
  intro e he eq
  obtain ⟨b, c, ⟨i, v⟩, hw, hc, hi⟩ := sat e he (.inr (color e.1))
  have hu : active es (side e b) := ⟨e, he, b, rfl⟩
  have hie : i = ⟨1, by omega⟩ := Fin.ext hi
  rw [hie] at hw
  have hcol : c = color (side e b) := by cases b <;> simp [side, hc, eq]
  rw [hcol] at hw
  exact (flip _ _ hu).mp ⟨v, hw⟩ (ok _ hu)

/-! ### Relabeling and isolated vertices -/

-- For at least two vertices, every point on the path is incident to one of its arcs.
private theorem sol_image {V W : Type} {R : V → V → Prop} {T : W → W → Prop}
    {f : V → W} (hi : Function.Injective f)
    (he : ∀ a b, T a b ↔ ∃ x y, R x y ∧ f x = a ∧ f y = b) {k : ℕ} (hk : 2 ≤ k) :
    Sol T k ↔ Sol R k := by
  have edge (x y : V) : T (f x) (f y) ↔ R x y := by
    simp [he, hi.eq_iff]
  constructor
  · rintro ⟨S, hd, hf⟩
    refine ⟨S ∘ f, ?_, fun h => hf (h.map hi (fun _ _ h => (edge _ _).2 h))⟩
    intro y hy
    obtain ⟨a, ha, ht⟩ := hd _ hy
    obtain ⟨x, z, h, rfl, hz⟩ := (he _ _).1 ht
    exact ⟨x, ha, hi hz ▸ h⟩
  · rintro ⟨S, hd, hf⟩
    let U := fun a => ∀ x, f x = a → S x
    have eq (x) : U (f x) ↔ S x := by simp [U, hi.eq_iff]
    refine ⟨U, ?_, ?_⟩
    · intro a ha
      unfold U at ha
      push Not at ha
      obtain ⟨y, rfl, hy⟩ := ha
      obtain ⟨x, hx, h⟩ := hd y hy
      exact ⟨f x, (eq x).2 hx, (edge _ _).2 h⟩
    rintro ⟨p, hp, hs, ht⟩
    have pre (i : Fin k) : ∃ x, f x = p i := by
      by_cases h : i.val + 1 < k
      · obtain ⟨x, _, _, hx, _⟩ := (he _ _).1 (ht i ⟨_, h⟩ rfl)
        exact ⟨x, hx⟩
      · obtain ⟨_, y, _, _, hy⟩ := (he _ _).1 (ht ⟨i.val - 1, by omega⟩ i (by simp; omega))
        exact ⟨y, hy⟩
    choose q hq using pre
    exact hf ⟨q, fun i j h => hp (by rw [← hq i, ← hq j, h]), fun i => hs i _ (hq i),
      fun i j h => (edge _ _).1 (by rw [hq, hq]; exact ht i j h)⟩

private def asInstance (as : List Edge) : KernelInstance :=
  (2 ^ (bitEncode as).length, as)

private theorem in_bounds {a : Edge} {as : List Edge} (h : a ∈ as) :
    a.1 < (asInstance as).1 ∧ a.2 < (asInstance as).1 := by
  have hl : (bitEncode a).length ≤ (bitEncode as).length := by
    induction as with
    | nil => simp at h
    | cons b bs ih =>
      rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, List.length_append, length_delimit]
      rcases List.mem_cons.mp h with rfl | h
      · omega
      · have := ih h; omega
  rw [BinaryNatEncoding.bitEncode_pair_nat_length] at hl
  exact ⟨Nat.size_le.mp (by omega), Nat.size_le.mp (by omega)⟩

private theorem asInstance_sol (as : List Edge) {k : ℕ} (hk : 2 ≤ k) :
    KPathFreeDominatingSetFeasible k (asInstance as) ↔ Sol (fun a b => (a, b) ∈ as) k := by
  classical
  let I := asInstance as
  have img (a b : ℕ) : (a, b) ∈ as ↔ ∃ x y : Fin I.1,
      (Graph I).Adj x y ∧ x.val = a ∧ y.val = b := by
    constructor
    · intro h
      exact ⟨⟨a, (in_bounds h).1⟩, ⟨b, (in_bounds h).2⟩, h, rfl, rfl⟩
    · rintro ⟨x, y, h, rfl, rfl⟩; exact h
  rw [sol_image Fin.val_injective img hk]
  constructor
  · rintro ⟨S, hd, hf⟩
    refine ⟨fun x => x ∈ S, hd, ?_⟩
    rintro ⟨p, hp, hs, ha⟩
    exact hf ⟨p, hp, hs, fun i h => ha i ⟨_, h⟩ rfl⟩
  · rintro ⟨S, hd, hf⟩
    refine ⟨Finset.univ.filter S, ?_, ?_⟩
    · simpa [Dom] using hd
    rintro ⟨p, hp, hs, ha⟩
    refine hf ⟨p, hp, fun i => (Finset.mem_filter.mp (hs i)).2, ?_⟩
    intro i j h
    exact (show (⟨i.val + 1, by omega⟩ : Fin k) = j from Fin.ext h) ▸ ha i (by omega)

/-! ### A fixed list of templates, instantiated once per edge -/

private abbrev Slot := Site B D Bool

private inductive Pattern : Slot B D → Slot B D → Prop
  | wheel {b c x y} : ringArc B x y → Pattern (.inl (b, c, x)) (.inl (b, c, y))
  | test {t x y} : D.arc x y → Pattern (.inr ((true, false), t, x)) (.inr ((true, false), t, y))
  | link {b c x t y} : fires b c x.1.val t →
      Pattern (.inl (b, c, x)) (.inr ((true, false), t, y))

private def templates : List (Slot B D × Slot B D) := by
  classical
  letI := Fintype.ofFinite (Slot B D)
  exact (Finset.univ.filter fun p => Pattern B D p.1 p.2).toList

private theorem mem_templates (x y : Slot B D) : (x, y) ∈ templates B D ↔ Pattern B D x y := by
  classical
  simp [templates]

private def place (e : Edge) : Slot B D → Site B D ℕ
  | .inl (b, c, x) => .inl (side e b, c, x)
  | .inr (_, t, x) => .inr (e, t, x)

private def expand (label : Site B D ℕ → ℕ) (e : Edge) : List Edge :=
  (templates B D).map fun p => (label (place B D e p.1), label (place B D e p.2))

private theorem mem_arcs (label : Site B D ℕ → ℕ) (es : List Edge) (a b : ℕ) :
    (a, b) ∈ (es.flatMap (expand B D label)).dedup ↔
      ∃ x y, Arc B D es x y ∧ label x = a ∧ label y = b := by
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨⟨x, y⟩, hp, hxy⟩ := List.mem_map.mp h
    refine ⟨place B D e x, place B D e y, ?_, (Prod.mk.inj hxy).1, (Prod.mk.inj hxy).2⟩
    cases (mem_templates B D x y).mp hp with
    | wheel ha => exact .wheel ⟨e, he, _, rfl⟩ ha
    | test ha => exact .test he ha
    | link ha => exact .link he ha
  · rintro ⟨x, y, ha, rfl, rfl⟩
    cases ha with
    | @wheel u c x y hu h =>
      obtain ⟨e, he, s, rfl⟩ := hu
      exact ⟨e, he, List.mem_map.mpr ⟨_, (mem_templates B D _ _).2
        (.wheel (b := s) (c := c) h), rfl⟩⟩
    | @test e t x y he h =>
      exact ⟨e, he, List.mem_map.mpr ⟨_, (mem_templates B D _ _).2 (.test (t := t) h), rfl⟩⟩
    | @link e s c x t y he h =>
      exact ⟨e, he, List.mem_map.mpr ⟨_, (mem_templates B D _ _).2 (.link (x := x) (y := y) h),
        rfl⟩⟩

private theorem decision (hr : 1 ≤ r) {label : Site B D ℕ → ℕ} (hi : Function.Injective label)
    (es : List Edge) :
    kPathFreeDominatingSetDec (r + 1)
      (bitEncode (asInstance (es.flatMap (expand B D label)).dedup)) = true ↔
      ∃ c, ColProper c es := by
  classical
  let as := (es.flatMap (expand B D label)).dedup
  have hw : WellFormed (asInstance as) := by
    refine ⟨List.nodup_dedup _, ?_⟩
    rintro ⟨a, b⟩ h
    refine ⟨(in_bounds h).1, (in_bounds h).2, ?_⟩
    obtain ⟨x, y, ha, rfl, rfl⟩ := (mem_arcs B D label es a b).1 h
    exact fun e => arc_irrefl B D es x ((hi e).symm ▸ ha)
  have hk : 2 ≤ r + 1 := by omega
  simp only [kPathFreeDominatingSetDec, bitDecode_bitEncode, decide_eq_true_eq,
    asInstance_sol _ hk, sol_image hi (mem_arcs B D label es) hk]
  exact ⟨fun h => to_coloring B D hr h.2, fun ⟨c, hc⟩ => ⟨hw, from_coloring B D hr c hc⟩⟩

/-! ### A size-controlled loop over frames

The unread input is nested in `d` delimiters. Consuming one frame frees enough bits for
its whole expansion, even though the constant factor of expansion depends on `k`.
-/

private abbrev Word := List Bool

private theorem polySelf : IsPolyTime (fun s : Word => s) :=
  ⟨Turing.idComputableInPolyTime bitEncode⟩

private def frames (xs : List Word) := (xs.map delimit).flatten

private theorem frames_cons (x : Word) (xs : List Word) :
    frames (x :: xs) = delimit x ++ frames xs := rfl

private theorem lift_poly {f : Word → Word} (h : IsPolyTime f) (d : ℕ) :
    IsPolyTime f^[d] := by
  induction d with
  | zero => exact polySelf
  | succ d ih => exact h.comp ih

private theorem unpad (d : ℕ) (x : Word) : firstFrame^[d] (delimit^[d] x) = x := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply',
      show firstFrame (delimit _) = _ from by simpa using firstFrame_delimit (delimit^[d] x) []]
    exact ih

private theorem pad_length (d : ℕ) (x : Word) :
    (delimit^[d] x).length = 2 ^ d * x.length + (delimit^[d] []).length := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' delimit d [],
      length_delimit, length_delimit, ih, pow_succ, Nat.mul_right_comm]
    omega

private theorem unpad_length (d : ℕ) (x : Word) :
    2 ^ d * (firstFrame^[d] x).length ≤ x.length := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply, pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 (ih _)).trans (by have := length_frames x; omega)

private def st (d : ℕ) (xs acc : Word) := delimit (delimit^[d] xs) ++ acc

private def tick (d : ℕ) (emit : Word → Word → Word) (s : Word) : Word :=
  let xs := firstFrame^[d] (firstFrame s)
  if xs.isEmpty then s
  else st d (afterFrame xs) (afterFrame s ++ emit (firstFrame xs) (afterFrame xs))

private theorem tick_poly {emit : Word → Word → Word}
    (hp : IsPolyTime fun x => emit (firstFrame x) (afterFrame x)) (d : ℕ) :
    IsPolyTime (tick d emit) := by
  have hx := polyFirstFrame.comp (lift_poly polyFirstFrame d)
  exact polyIte (hx.comp polyIsEmpty) polySelf (polyPack
    ((hx.comp polyAfterFrame).comp (lift_poly polyDelimit d))
    (polyAppend polyAfterFrame (hx.comp hp)))

private theorem tick_size {emit : Word → Word → Word} (d : ℕ)
    (hs : ∀ x y, (emit x y).length ≤ d * x.length + d) (s : Word) :
    (tick d emit s).length ≤ s.length + (2 * (delimit^[d] []).length + 1 + d) := by
  let xs := firstFrame^[d] (firstFrame s)
  have h₁ := Nat.mul_le_mul_left (2 ^ d) (length_frames xs)
  rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_right_comm] at h₁
  have h₂ := unpad_length d (firstFrame s)
  have h₃ := length_frames s
  have h₄ := hs (firstFrame xs) (afterFrame xs)
  have h₅ := Nat.mul_le_mul_right (firstFrame xs).length (Nat.lt_two_pow_self (n := d)).le
  change (if xs.isEmpty then s else st d (afterFrame xs)
    (afterFrame s ++ emit (firstFrame xs) (afterFrame xs))).length ≤ _
  split
  · omega
  · simp only [st, List.length_append, length_delimit]
    rw [pad_length d (afterFrame xs)]
    change 2 ^ d * xs.length ≤ _ at h₂
    omega

private def process (emit : Word → Word → Word) : List Word → Word
  | [] => []
  | x :: xs => emit x (frames xs) ++ process emit xs

private theorem tick_run (emit : Word → Word → Word) (d : ℕ) (xs : List Word)
    (acc : Word) (n : ℕ) (hn : xs.length ≤ n) :
    (tick d emit)^[n] (st d (frames xs) acc) = st d [] (acc ++ process emit xs) := by
  induction xs generalizing acc n with
  | nil =>
    have hfix : tick d emit (st d [] acc) = st d [] acc := by simp [tick, st, unpad]
    simpa [frames, process] using Function.iterate_fixed hfix n
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hstep : tick d emit (st d (frames (x :: xs)) acc) =
          st d (frames xs) (acc ++ emit x (frames xs)) := by
        have e : (delimit x ++ frames xs).isEmpty = false := by cases x <;> rfl
        simp only [tick, st, firstFrame_delimit, afterFrame_delimit, unpad, frames_cons, e]
        rfl
      rw [Function.iterate_succ_apply, hstep, ih _ n (by simpa using hn), process,
        List.append_assoc]

private theorem process_poly {emit : Word → Word → Word}
    (hp : IsPolyTime fun x => emit (firstFrame x) (afterFrame x)) (d : ℕ)
    (hs : ∀ x y, (emit x y).length ≤ d * x.length + d) :
    ∃ f : Word → Word, IsPolyTime f ∧ ∀ xs, f (frames xs) = process emit xs := by
  have init : IsPolyTime (fun s => st d s []) :=
    polyPack (lift_poly polyDelimit d) (polyConst [])
  have loop := IsPolyTime.iterate (tick_poly hp d) (3 * (2 * (delimit^[d] []).length + 1 + d))
    (fun s => by rw [length_bitEncode_bits, length_bitEncode_bits]; have := tick_size d hs s; omega)
  refine ⟨_, (init.comp loop).comp polyAfterFrame, ?_⟩
  intro xs
  have le : xs.length ≤ (bitEncode (st d (frames xs) [])).length + 1 := by
    have h : xs.length ≤ (frames xs).length := length_le_length_flatten_delimit xs
    have h' := unpad_length d (delimit^[d] (frames xs))
    rw [unpad] at h'
    have h'' := Nat.le_mul_of_pos_left (frames xs).length (show 0 < 2 ^ d by positivity)
    simp only [length_bitEncode_bits, st, List.length_append, length_delimit]
    omega
  simp only [Function.comp_apply]
  rw [tick_run emit d xs [] _ le, st, afterFrame_delimit, List.nil_append]

/-! ### Canonical bit strings and duplicate removal -/

-- A trailing one makes every word into a canonical binary name.
private def number (s : Word) := Computability.decodeNat (s ++ [true])

private theorem number_code (s : Word) : bitEncode (number s) = s ++ [true] := by
  apply (Cslib.Complexity.SatVerifier.encodeNat_decodeNat_eq_iff _).2
  exact Or.inr (by simp)

private theorem number_inj : Function.Injective number := by
  intro a b h
  have := congrArg bitEncode h
  simpa only [number_code, List.append_cancel_right_eq] using this

private theorem encode_frames (as : List Edge) : bitEncode as = frames (as.map bitEncode) := by
  induction as with
  | nil => rfl
  | cons a as ih => rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_cons, ih]; rfl

private def same (x y : Word) := decide (number x = number y)

private def keepLast (x ys : Word) := if anyF same x ys then [] else delimit x

private theorem keepLast_poly : IsPolyTime fun s => keepLast (firstFrame s) (afterFrame s) := by
  have h : IsPolyTime fun s => same (firstFrame s) (afterFrame s) :=
    polyNatEq (polyAppend polyFirstFrame (polyConst [true]))
      (polyAppend polyAfterFrame (polyConst [true]))
  exact polyIte (polyAnyF (P := same) h polyFirstFrame polyAfterFrame) (polyConst [])
    (polyFirstFrame.comp polyDelimit)

private theorem keepLast_code (a : Edge) (as : List Edge) :
    keepLast (bitEncode a) (frames (as.map bitEncode)) =
      if a ∈ as then [] else delimit (bitEncode a) := by
  have inj : Function.Injective (bitEncode (α := Edge)) := by
    intro a b e
    simpa using congrArg (bitDecode (α := Edge)) e
  have h : anyF same (bitEncode a) (frames (as.map bitEncode)) = true ↔ a ∈ as := by
    simp only [anyF, frames, undelimitBlocks_flatten_delimit]
    simp [List.any_eq_true, same, number_inj.eq_iff, inj.eq_iff]
  simp only [keepLast, h]

private theorem dedup_poly :
    ∃ f : Word → Word, IsPolyTime f ∧ ∀ as : List Edge, f (bitEncode as) = bitEncode as.dedup := by
  obtain ⟨f, hp, hf⟩ := process_poly (emit := keepLast) keepLast_poly 2 (by
    intro x y
    unfold keepLast
    split <;> simp [length_delimit])
  refine ⟨f, hp, fun as => ?_⟩
  rw [encode_frames as, hf]
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons, process, keepLast_code, ih, List.dedup_cons]
    split <;> rfl

/-! ### Parsing the unary edge stream -/

private def unary (u : ℕ) := List.replicate u true
private def payload (e : Edge) := delimit (unary e.1) ++ unary e.2

private def parseStep : Option Bool → Bool → Option Bool × Word
  | none, true => (none, [])
  | none, false => (some true, [])
  | some true, true => (some true, [true, true, true, true])
  | some true, false => (some false, [true, false])
  | some false, true => (some false, [true, true])
  | some false, false => (some true, [false])

private def parse := scan parseStep (fun _ => [])

private theorem parse_one (u v : ℕ) (s : Word) :
    parse (some true) (unary u ++ false :: (unary v ++ false :: s)) =
      delimit (payload (u, v)) ++ parse (some true) s := by
  induction u with
  | zero =>
    induction v with
    | zero => rfl
    | succ v ih =>
      simp only [parse, unary, payload, List.replicate_succ, List.replicate_zero, List.nil_append,
        List.cons_append, delimit, scan, parseStep, List.cons.injEq, true_and] at ih ⊢
      exact ih
  | succ u ih =>
    simp only [parse, unary, payload, List.replicate_succ, List.cons_append, delimit, scan,
      parseStep, List.cons.injEq, true_and] at ih ⊢
    exact ih

private theorem parse_graph (n : ℕ) (es : List Edge) :
    parse none (encodeE n es) = frames (es.map payload) := by
  rw [encodeE_eq]
  induction n with
  | succ n ih => simpa [List.replicate_succ, parse, scan, parseStep] using ih
  | zero =>
    change parse (some true) (edgeBits es) = frames (es.map payload)
    induction es with
    | nil => rfl
    | cons e es ih =>
      have eq : edgeBits (e :: es) = unary e.1 ++ false :: (unary e.2 ++ false :: edgeBits es) :=
        by simp [edgeBits, unary]
      rw [eq, parse_one, ih, List.map_cons, frames_cons]

/-! ### Binary names and template expansion -/

private def SmallMap (f : Word → Word) : Prop :=
  IsPolyTime f ∧ ∃ d : ℕ, ∀ x, (f x).length ≤ d * x.length + d

private theorem small_const (w : Word) : SmallMap (fun _ => w) :=
  ⟨polyConst w, w.length, fun _ => Nat.le_add_left _ _⟩

private theorem SmallMap.append {f g : Word → Word} (hf : SmallMap f) (hg : SmallMap g) :
    SmallMap (fun x => f x ++ g x) := by
  obtain ⟨pf, a, ha⟩ := hf
  obtain ⟨pg, b, hb⟩ := hg
  refine ⟨polyAppend pf pg, a + b, fun x => ?_⟩
  rw [List.length_append, Nat.add_mul]
  have := ha x
  have := hb x
  omega

private theorem SmallMap.frame {f : Word → Word} (hf : SmallMap f) :
    SmallMap (fun x => delimit (f x)) := by
  obtain ⟨pf, a, ha⟩ := hf
  refine ⟨pf.comp polyDelimit, 2 * a + 1, fun x => ?_⟩
  rw [length_delimit, Nat.add_mul, Nat.mul_assoc]
  have := ha x
  omega

private theorem small_id : SmallMap (fun x => x) := ⟨polySelf, 1, by simp⟩

private theorem small_side (b : Bool) : SmallMap (if b then firstFrame else afterFrame) := by
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨polyAfterFrame, 1, fun x => by
      simp only [one_mul]; have := length_afterFrame_le x; omega⟩
  · exact ⟨polyFirstFrame, 1, fun x => by
      simp only [one_mul]; have := length_frames x; omega⟩

private abbrev Tag := (Fin 3 × Wheel B) ⊕ (Clause × D.V)

private theorem pack_inj {a b c d : Word} (h : delimit a ++ b = delimit c ++ d) :
    a = c ∧ b = d := by
  exact ⟨by simpa using congrArg firstFrame h, by simpa using congrArg afterFrame h⟩

private theorem unary_inj : Function.Injective unary := by
  intro u v h
  simpa [unary] using congrArg List.length h

private theorem payload_inj : Function.Injective payload := by
  intro e f h
  obtain ⟨h₁, h₂⟩ := pack_inj h
  exact Prod.ext (unary_inj h₁) (unary_inj h₂)

variable (tag : Tag B D → Word)

private def label : Site B D ℕ → ℕ
  | .inl (u, z) => number (delimit (tag (.inl z)) ++ unary u)
  | .inr (e, z) => number (delimit (tag (.inr z)) ++ payload e)

private theorem label_inj (ht : Function.Injective tag) : Function.Injective (label B D tag) := by
  rintro (⟨u, z⟩ | ⟨e, z⟩) (⟨v, w⟩ | ⟨f, w⟩) h
  all_goals
    obtain ⟨a, b⟩ := pack_inj (number_inj h)
    have := ht a
  · rw [unary_inj b, Sum.inl.inj this]
  · contradiction
  · contradiction
  · rw [payload_inj b, Sum.inr.inj this]

-- The same wheel, wherever referenced, gets the same name. A clause is local to its edge.
private def render : Slot B D → Word → Word
  | .inl (b, z), s => delimit (tag (.inl z)) ++ (if b then firstFrame else afterFrame) s ++ [true]
  | .inr (_, z), s => delimit (tag (.inr z)) ++ s ++ [true]

private theorem render_small (v : Slot B D) : SmallMap (render B D tag v) := by
  rcases v with ⟨b, z⟩ | ⟨_, z⟩
  · exact ((small_const _).append (small_side b)).append (small_const [true])
  · exact ((small_const _).append small_id).append (small_const [true])

private theorem render_ok (v : Slot B D) (e : Edge) :
    render B D tag v (payload e) = bitEncode (label B D tag (place B D e v)) := by
  rcases v with ⟨b, z⟩ | ⟨_, z⟩
  · cases b <;> simp [render, place, label, number_code, side, payload,
      -BinaryNatEncoding.bitEncode_nat]
  · simp only [render, place, label, number_code]

private def emitList (ps : List (Slot B D × Slot B D)) (x : Word) :=
  ps.flatMap fun p => delimit (delimit (render B D tag p.1 x) ++ render B D tag p.2 x)

private theorem emit_small (ps : List (Slot B D × Slot B D)) : SmallMap (emitList B D tag ps) := by
  induction ps with
  | nil => exact small_const []
  | cons p ps ih =>
    exact (((render_small B D tag p.1).frame.append (render_small B D tag p.2)).frame).append ih

private theorem emit_ok (ps : List (Slot B D × Slot B D)) (e : Edge) (as : List Edge) :
    emitList B D tag ps (payload e) ++ bitEncode as = bitEncode
      (ps.map (fun p =>
        (label B D tag (place B D e p.1), label B D tag (place B D e p.2))) ++ as) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.cons_append, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    unfold emitList at ih ⊢
    rw [List.flatMap_cons, List.append_assoc, ih, render_ok, render_ok]
    rfl

private theorem expand_poly : ∃ f : Word → Word, IsPolyTime f ∧ ∀ n es,
    f (encodeE n es) = bitEncode (es.flatMap (expand B D (label B D tag))) := by
  let emit := fun x (_ : Word) => emitList B D tag (templates B D) x
  obtain ⟨hp, d, hd⟩ := emit_small B D tag (templates B D)
  obtain ⟨f, hf, he⟩ := process_poly (emit := emit) (polyFirstFrame.comp hp) d (fun x _ => hd x)
  refine ⟨f ∘ parse none, (polyScan parseStep (fun _ => []) none).comp hf, fun n es => ?_⟩
  rw [Function.comp_apply, parse_graph, he]
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, process, ih, List.flatMap_cons]
    exact emit_ok B D tag (templates B D) e _

private theorem count_poly :
    IsPolyTime fun x : Word => List.replicate x.length false ++ [true] := by
  let step := fun (_ : Unit) (_ : Bool) => ((), [false])
  convert polyScan step (fun _ => [true]) () using 2 with x
  induction x with
  | nil => rfl
  | cons b x ih => simp [List.replicate_succ, scan, step, ih]

private theorem graph_map : ∃ f : Word → Word, IsPolyTime f ∧ ∀ n es,
    f (encodeE n es) =
      bitEncode (asInstance (es.flatMap (expand B D (label B D tag))).dedup) := by
  obtain ⟨f, hf, h⟩ := expand_poly B D tag
  obtain ⟨g, hg, h'⟩ := dedup_poly
  have hp := hf.comp hg
  refine ⟨_, polyPack (hp.comp count_poly) hp, fun n es => ?_⟩
  simp only [Function.comp_apply, h, h']
  change _ = delimit (Computability.encodeNat (2 ^ _)) ++ _
  rw [Emit3.encodeNat_two_pow]
  rfl

include B D in
private theorem reduction (hr : 1 ≤ r) :
    Cslib.Complexity.PolyManyOneRed Cslib.CookLevin.satDec (kPathFreeDominatingSetDec (r + 1)) := by
  obtain ⟨n, ⟨equiv⟩⟩ := Finite.exists_equiv_fin (Tag B D)
  let t := fun a => unary (equiv a).val
  have ht : Function.Injective t := unary_inj.comp (Fin.val_injective.comp equiv.injective)
  obtain ⟨f, hp, he⟩ := graph_map B D t
  have good (m : ℕ) (es : List Edge) (hb : ∀ e ∈ es, e.1 < m ∧ e.2 < m ∧ e.1 ≠ e.2) :
      col3Dec (encodeE m es) = kPathFreeDominatingSetDec (r + 1) (f (encodeE m es)) := by
    have hrange : ∀ e ∈ es, e.1 < m ∧ e.2 < m := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
    rw [Bool.eq_iff_iff, col3Dec_encodeE_eq_true, and_iff_right hrange,
      colorable_iff_exists_colProper hb, he, decision B D hr (label_inj B D t ht)]
  refine ⟨f ∘ reduceCol, isPolyTime_reduceCol.comp hp, fun x => ?_⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, reduceCol]
  cases Cslib.CookLevin.decodeCNF x with
  | none => exact good _ _ (by decide)
  | some φ => exact good _ _ (fun e h => (colGood_colSt φ).em_lt e (List.mem_reverse.mp h))

/-- **SAT reduces to k-PATH-FREE DOMINATING SET for every fixed `k ≥ 2`.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Bar-Yehuda and Vishkin (1982). -/
public theorem satDec_polyManyOneRed_kPathFreeDominatingSet (k : ℕ) (_hk : 2 ≤ k) :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec (kPathFreeDominatingSetDec k) := by
  obtain _ | r := k
  · omega
  have hr : 1 ≤ r := by omega
  obtain ⟨B⟩ := blocks_exist r hr
  exact reduction B (raise B hr) hr

end

end MetaMathlibExt.Complexity.NPComplete.KPathFreeDominatingSet
