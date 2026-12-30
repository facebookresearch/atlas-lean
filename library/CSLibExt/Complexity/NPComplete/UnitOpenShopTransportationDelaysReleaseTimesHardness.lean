/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimesDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# SAT reduces to the two-machine unit open shop with release dates and delays

`satDec_polyManyOneRed_unitOpenShopTransportationDelaysReleaseTimes` uses the graph from the
reduction to three-coloring. Each vertex has one window per color. Delaying the first signal
in a window forces every edge signal in that window to move one tick to the right. The second
operations test that at least one color moves at each vertex and that the same color never
moves at both ends of an edge.

A window has `k` ticks: the vertex, one tick per edge, and a filler. At each tick a pin
occupies one machine. The other machine runs either a signal released at that tick or the
filler, which is available from the start. The budget charges two first operations per tick
and the minimum gap for each job. `window` shows that no other window can subsidize a late
start, so every gap is tight and the guards start at release. The guards block second
operations that would let pins move or signals move by more than one tick. Thus a shifted
signal displaces the next signal, and a proper coloring schedules the chosen wires by moving
their fillers to the front.
-/

namespace MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes

open UnitFlowShopTransportationDelaysReleaseTimes
  (UnitFlowShopTransportationDelaysReleaseTimesInstance Job releaseDate delay WellFormed)
open MetaMathlibExt BitstringEncoding ComplexityTheory Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.Karp

-- An extra column records the first start charged to the budget. Only the release date and
-- delay go into the job list.
private abbrev Row := (ℕ × ℕ) × ℕ

private def pack (l : List Row) : UnitFlowShopTransportationDelaysReleaseTimesInstance :=
  (l.map Prod.fst, (l.map fun r => r.2 + (r.1.2 + 2)).sum)

private def Lists {I A : Type} (l : List A) (f : I → A) : Prop :=
  ∃ n, ∃ e : I ≃ Fin n, l = List.ofFn fun i => f (e.symm i)

variable {I A B J : Type}

private theorem Lists.map {l : List A} {f : I → A} (h : Lists l f) (g : A → B) :
    Lists (l.map g) (fun i => g (f i)) := by
  obtain ⟨n, e, rfl⟩ := h
  exact ⟨n, e, by simp [Function.comp_def]⟩

private theorem Lists.prod {l : List A} {r : List B} {f : I → A} {g : J → B}
    (hl : Lists l f) (hr : Lists r g) :
    Lists (l.product r) (fun x : I × J => (f x.1, g x.2)) := by
  obtain ⟨n, e, rfl⟩ := hl
  obtain ⟨m, d, rfl⟩ := hr
  refine ⟨n * m, (Equiv.prodCongr e d).trans finProdFinEquiv, ?_⟩
  rw [List.ofFn_mul, List.product, List.flatMap_def, List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [Function.comp_apply, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have h : (⟨i.val * m + j.val, by
      have h' := Nat.mul_le_mul_right m (show i.val + 1 ≤ n from i.isLt)
      rw [Nat.add_mul, one_mul] at h'
      omega⟩ :
      Fin (n * m)) = finProdFinEquiv (i, j) := by
    apply Fin.ext
    simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]
  rw [h]
  simp

private theorem Lists.append {l r : List A} {f : I → A} {g : J → A}
    (hl : Lists l f) (hr : Lists r g) :
    Lists (l ++ r) (Sum.elim f g) := by
  obtain ⟨n, e, rfl⟩ := hl
  obtain ⟨m, d, rfl⟩ := hr
  refine ⟨n + m, (Equiv.sumCongr e d).trans finSumFinEquiv, ?_⟩
  rw [List.ofFn_add]
  congr 1 <;> apply congrArg List.ofFn <;> funext i
  · change _ = Sum.elim f g ((Equiv.sumCongr e d).symm
      (finSumFinEquiv.symm (finSumFinEquiv (.inl i))))
    simp
  · change _ = Sum.elim f g ((Equiv.sumCongr e d).symm
      (finSumFinEquiv.symm (finSumFinEquiv (.inr i))))
    simp

private theorem listsRange (n : ℕ) : Lists (List.range n) (fun i : Fin n => i.val) := by
  refine ⟨n, Equiv.refl _, ?_⟩
  apply List.ext_getElem <;> simp

private def Separate (t : I → ℕ) (p : I → Fin 2) : Prop :=
  ∀ ⦃i j⦄, t i = t j → p i = p j → i = j

private theorem Separate.three {t : I → ℕ} {p : I → Fin 2} (h : Separate t p)
    {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (a : t i = t j) (b : t i = t k) : False := by
  have x : p i ≠ p j := fun e => ij (h a e)
  have y : p i ≠ p k := fun e => ik (h b e)
  have z : p j ≠ p k := fun e => jk (h (a.symm.trans b) e)
  omega

private theorem unpack [Fintype I] {l : List Row} {r : I → Row} (hl : Lists l r) :
    ∃ e : I ≃ Job (pack l), (∀ i, releaseDate (pack l) (e i) = (r i).1.1) ∧
      (∀ i, delay (pack l) (e i) = (r i).1.2) ∧
      (pack l).2 = ∑ i, ((r i).2 + ((r i).1.2 + 2)) := by
  obtain ⟨n, d, rfl⟩ := hl
  let e := d.trans (finCongr (show n = (pack (List.ofFn fun i => r (d.symm i))).1.length by
    simp [pack]))
  refine ⟨e, ?_, ?_, ?_⟩
  · intro i
    simp only [releaseDate, pack, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    change (r (d.symm (d i))).1.1 = _
    rw [d.symm_apply_apply]
  · intro i
    simp only [delay, pack, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    change (r (d.symm (d i))).1.2 = _
    rw [d.symm_apply_apply]
  · simp only [pack, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
    exact Equiv.sum_comp d.symm (fun i => (r i).2 + ((r i).1.2 + 2))

private theorem tight [Fintype I] {l : List Row} {r : I → Row} (hl : Lists l r)
    (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible (pack l))
    (lower : ∀ (a : I → ℕ) (p : I → Fin 2), Separate a p → (∀ i, (r i).1.1 ≤ a i) →
      ∑ i, (r i).2 ≤ ∑ i, a i) :
    ∃ (a : I → ℕ) (p : I → Fin 2), Separate a p ∧
      Separate (fun i => a i + 1 + (r i).1.2) p ∧ (∀ i, (r i).1.1 ≤ a i) ∧
      ∑ i, a i = ∑ i, (r i).2 := by
  obtain ⟨e, hr, hd, hK⟩ := unpack hl
  obtain ⟨σ, ⟨⟨hinj, -, -⟩, hlag⟩, hrel, hsum⟩ := h
  let p (i : I) : Fin 2 := if σ 0 (e i) ≤ σ 1 (e i) then 0 else 1
  let a (i : I) := σ (p i) (e i)
  let z (i : I) := σ (1 - p i) (e i)
  have ha : Separate a p := by
    intro i j h hp
    unfold a at h
    rw [hp] at h
    exact e.injective (hinj _ h)
  have hz : Separate z p := by
    intro i j h hp
    unfold z at h
    rw [hp] at h
    exact e.injective (hinj _ h)
  have hrel' : ∀ i, (r i).1.1 ≤ a i := fun i => (hr i) ▸ hrel (p i) (e i)
  have hspec (i : I) : a i + 1 + (r i).1.2 ≤ z i ∧ z i = max (σ 0 (e i)) (σ 1 (e i)) := by
    have hi := hlag (e i)
    rw [hd] at hi
    unfold a z p
    split <;> norm_num <;> omega
  rw [← e.sum_comp, hK] at hsum
  have hle (i : I) : a i + ((r i).1.2 + 2) ≤ max (σ 0 (e i)) (σ 1 (e i)) + 1 := by
    have := hspec i
    omega
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hle i)
  have hmin := lower a p ha hrel'
  have heq : ∑ i, (a i + ((r i).1.2 + 2)) = ∑ i, (max (σ 0 (e i)) (σ 1 (e i)) + 1) := by
    simp only [Finset.sum_add_distrib] at hsum htotal ⊢
    omega
  have ht := (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp heq
  have ht' : (fun i => a i + 1 + (r i).1.2) = z := by
    funext i
    have := ht i (Finset.mem_univ _)
    have := hspec i
    omega
  refine ⟨a, p, ha, ht' ▸ hz, hrel', ?_⟩
  simp only [Finset.sum_add_distrib] at hsum htotal
  omega

private theorem realize [Fintype I] {l : List Row} {r : I → Row} (hl : Lists l r)
    (a z : I → ℕ) (p : I → Fin 2) (ha : Separate a p) (hz : Separate z p)
    (hsep : ∀ i j, a i < z j) (hr : ∀ i, (r i).1.1 ≤ a i)
    (hlag : ∀ i, z i = a i + 1 + (r i).1.2) (hsum : ∑ i, a i = ∑ i, (r i).2) :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible (pack l) := by
  obtain ⟨e, hr', hd, hK⟩ := unpack hl
  let σ (m : Fin 2) (j : Job (pack l)) := if m = p (e.symm j) then a (e.symm j) else z (e.symm j)
  have hs (m i) : σ m (e i) = if m = p i then a i else z i := by simp [σ]
  have horder (i) : σ 0 (e i) = a i ∧ σ 1 (e i) = z i ∨
      σ 0 (e i) = z i ∧ σ 1 (e i) = a i := by
    rw [hs, hs]
    rcases show p i = 0 ∨ p i = 1 by omega with h | h <;> simp [h]
  refine ⟨σ, ⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
  · intro m i j he
    obtain ⟨i, rfl⟩ := e.surjective i
    obtain ⟨j, rfl⟩ := e.surjective j
    rw [hs, hs] at he
    apply congrArg e
    split at he <;> split at he
    · exact ha he (by omega)
    · exact ((hsep i j).ne he).elim
    · exact ((hsep j i).ne he.symm).elim
    · exact hz he (by omega)
  · intro j m m' he
    obtain ⟨i, rfl⟩ := e.surjective j
    have := hsep i i
    change σ m (e i) = σ m' (e i) at he
    rw [hs, hs] at he
    split at he <;> split at he <;> omega
  · intro i j h
    exact (List.not_mem_nil h).elim
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hd]
    have := hlag i
    rcases horder i with h | h <;> omega
  · intro m j
    obtain ⟨i, rfl⟩ := e.surjective j
    rw [hr', hs]
    split
    · exact hr i
    · exact (hr i).trans (hsep i i).le
  · rw [← e.sum_comp, hK]
    have he (i) : max (σ 0 (e i)) (σ 1 (e i)) + 1 = a i + ((r i).1.2 + 2) := by
      have := hlag i
      rcases horder i with h | h <;> omega
    simp only [he, Finset.sum_add_distrib, hsum, le_refl]

-- The first starts in a window are bounded below by two copies of every tick. Charge a
-- start before the end of the window its distance from that end, on its own machine.
private abbrev Tick (k : ℕ) := Fin k × Fin 2

private theorem window {k : ℕ} (b : ℕ) (a : Tick k → ℕ) (p : Tick k → Fin 2)
    (ha : Separate a p) (hb : ∀ i, b ≤ a i) :
    (∑ i : Tick k, (b + i.1.val)) ≤ ∑ i, min (b + k) (a i) := by
  let s := Finset.univ.filter fun i => a i < b + k
  let f (i : Tick k) : Tick k :=
    (if h : a i < b + k then ⟨a i - b, by have := hb i; omega⟩ else i.1, p i)
  have hv (i) (hi : i ∈ s) : (f i).1.val = a i - b := by
    simp [f, (Finset.mem_filter.mp hi).2]
  have hf : Set.InjOn f s := by
    intro i hi j hj he
    have e := congrArg (fun t : Tick k => t.1.val) he
    rw [hv i hi, hv j hj] at e
    exact ha (by have := hb i; have := hb j; omega) (congrArg Prod.snd he)
  have hd : (∑ i, (b + k - a i)) ≤ ∑ i : Tick k, (k - i.1.val) := by
    calc
      _ = ∑ i ∈ s, (b + k - a i) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hn
        simp at hn
        omega
      _ ≤ _ := Finset.sum_le_sum_of_injOn f hf (Finset.subset_univ _) (by
        intro i hi
        rw [hv i hi]
        have := hb i
        omega) (by intros; omega)
  have h₁ : (∑ i : Tick k, ((b + i.1.val) + (k - i.1.val))) = ∑ _ : Tick k, (b + k) :=
    Finset.sum_congr rfl fun i _ => by omega
  have h₂ : (∑ i, (min (b + k) (a i) + (b + k - a i))) = ∑ _ : Tick k, (b + k) :=
    Finset.sum_congr rfl fun i _ => by omega
  rw [Finset.sum_add_distrib] at h₁ h₂
  omega

/-! ### The job table -/

-- The first component supplies a unary upper bound on the vertices. The extra ticks are
-- the vertex test (first) and a movable filler (last).
private abbrev Net := List Bool × List (ℕ × ℕ)
private def labels (g : Net) := (0, 0) :: (g.2 ++ [(0, 0)])
private abbrev width (g : Net) := (labels g).length
-- A cell names a wire, a tick and the job at that tick (signal or filler = 0, pin = 1).
-- Each cell owns a late zone, even when its signal shares another cell's test. The two
-- guards per tick in each zone take their first operations before all the wire windows.
private abbrev Wire (g : Net) := Fin g.1.length × Fin 3
private abbrev Cell (g : Net) := Wire g × Tick (width g)
private abbrev Guard (g : Net) := Cell g × Tick (width g)
private abbrev Index (g : Net) := Cell g ⊕ Guard g

private def num (v c : ℕ) := v * 3 + c
private def addr (k w s b : ℕ) := (w * k + s) * 2 + b
private def guardSpan (n k : ℕ) := n * 3 * k * 2 * k
private def base (n k w : ℕ) := guardSpan n k + w * k
private def zone (n k t : ℕ) := base n k (n * 3) + t * (3 * k + 2)

-- The vertex test identifies all three colors. An edge test identifies just the two
-- endpoints, separately for each color. Pins (b = 1) use private addresses.
private def owner (v c s b u r : ℕ) :=
  if b = 0 then
    if s = 0 then num v 0 else num (if v = r then u else v) c
  else num v c

-- The filler starts at any tick of its window. Its second operation therefore uses the
-- unguarded region beyond offset k instead of the test slots.
private def origin (k s b : ℕ) := if b = 0 then if s + 1 = k then 0 else s else s
private def extra (k s b : ℕ) := if b = 0 then if s + 1 = k then k + 1 else 0 else 0

-- A pair of guards fills each forbidden time. At a signal test one of the two guards at
-- offset one goes instead to a spare tick, leaving room for one shifted signal.
private def stop (k b i d : ℕ) :=
  if b = 0 then if i = 0 then if d = 1 then 3 * k + 1 else 1 else i + 1 else i + 1

private def entry (a z q : ℕ) : Row := ((a, z - (a + 1)), q)

private abbrev Key := (ℕ × ℕ) × ((ℕ × ℕ) × ℕ) × ℕ
private def mainRow (n k : ℕ) (x : Key) : Row :=
  let v := x.1.1
  let c := x.1.2
  let s := x.2.1.2
  let b := x.2.2
  let w := owner v c s b x.2.1.1.1 x.2.1.1.2
  let a := base n k (num v c)
  entry (a + origin k s b) (zone n k (addr k w s b) + extra k s b) (a + s)

private def guardRow (n k : ℕ) (y : Key × ℕ × ℕ) : Row :=
  let x := y.1
  let t := addr k (num x.1.1 x.1.2) x.2.1.2 x.2.2
  let a := t * k + y.2.1
  entry a (zone n k t + stop k x.2.2 y.2.1 y.2.2) a

private def keys (g : Net) := ((List.range g.1.length).product (List.range 3)).product
  ((labels g).zipIdx.product (List.range 2))

private def rows (g : Net) :=
  (keys g).map (mainRow g.1.length (width g)) ++
    ((keys g).product ((List.range (width g)).product (List.range 2))).map
      (guardRow g.1.length (width g))

variable {g : Net}

private def key (x : Cell g) : Key :=
  ((x.1.1, x.1.2), (((labels g).get x.2.1, x.2.1), x.2.2))

private def row (g : Net) : Index g → Row := Sum.elim
  (fun x => mainRow g.1.length (width g) (key x))
  (fun y => guardRow g.1.length (width g) (key y.1, y.2.1, y.2.2))

private theorem listsRows (g : Net) : Lists (rows g) (row g) := by
  have hl : Lists (labels g).zipIdx (fun i : Fin (width g) => ((labels g).get i, i.val)) := by
    refine ⟨_, Equiv.refl _, ?_⟩
    apply List.ext_getElem <;> simp [width, List.get_eq_getElem]
  have hx : Lists (keys g) (@key g) :=
    ((listsRange g.1.length).prod (listsRange 3)).prod (hl.prod (listsRange 2))
  exact (hx.map (mainRow _ _)).append
    ((hx.prod ((listsRange (width g)).prod (listsRange 2))).map (guardRow _ _))

private def wire (w : Wire g) := num w.1 w.2
private def site (x : Cell g) := addr (width g) (wire x.1) x.2.1 x.2.2
private def start (w : Wire g) := base g.1.length (width g) (wire w)
private def late (g : Net) := zone g.1.length (width g)
private def mark (x : Cell g) := addr (width g)
  (owner x.1.1 x.1.2 x.2.1 x.2.2 ((labels g).get x.2.1).1 ((labels g).get x.2.1).2)
  x.2.1 x.2.2
private def first (x : Cell g) := start x.1 + origin (width g) x.2.1 x.2.2
private def last (x : Cell g) := late g (mark x) + extra (width g) x.2.1 x.2.2
private def early (y : Guard g) := site y.1 * width g + y.2.1.val
private def block (y : Guard g) := late g (site y.1) + stop (width g) y.1.2.2 y.2.1 y.2.2

private theorem radix_lt {a b k i : ℕ} (h : a < b) (hi : i < k) : a * k + i < b * k := by
  have h' := Nat.mul_le_mul_right k (show a + 1 ≤ b from h)
  rw [Nat.add_mul, one_mul] at h'
  omega

private theorem radix {a b k i j : ℕ} (hi : i < k) (hj : j < k)
    (h : a * k + i = b * k + j) : a = b ∧ i = j := by
  rcases lt_trichotomy a b with e | rfl | e
  · have := radix_lt e hi
    omega
  · omega
  · have := radix_lt e hj
    omega

private theorem wire_lt (w : Wire g) : wire w < g.1.length * 3 :=
  radix_lt w.1.isLt w.2.isLt

private theorem wire_inj {u v : Wire g} (h : wire u = wire v) : u = v := by
  obtain ⟨h₁, h₂⟩ := radix u.2.isLt v.2.isLt h
  exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)

private theorem addr_inj {k a b : ℕ} {i j : Tick k}
    (h : addr k a i.1 i.2 = addr k b j.1 j.2) : a = b ∧ i = j := by
  obtain ⟨h, h₂⟩ := radix i.2.isLt j.2.isLt h
  obtain ⟨h, h₁⟩ := radix i.1.isLt j.1.isLt h
  exact ⟨h, Prod.ext (Fin.ext h₁) (Fin.ext h₂)⟩

private theorem site_inj {x y : Cell g} (h : site x = site y) : x = y := by
  obtain ⟨h₁, h₂⟩ := addr_inj (i := x.2) (j := y.2) h
  exact Prod.ext (wire_inj h₁) h₂

private theorem early_lt (y : Guard g) : early y < guardSpan g.1.length (width g) :=
  radix_lt (radix_lt (radix_lt (wire_lt y.1.1) y.1.2.1.isLt) y.1.2.2.isLt) y.2.1.isLt

private theorem start_lt (w : Wire g) (i : Fin (width g)) (t : ℕ) :
    start w + i.val < late g t := by
  have := radix_lt (wire_lt w) i.isLt
  unfold start late zone base
  omega

private theorem first_lt (x : Cell g) : first x < last x := by
  have := start_lt x.1 x.2.1 (mark x)
  unfold first last origin
  split_ifs <;> omega

private theorem early_block (y : Guard g) : early y < block y := by
  have := early_lt y
  unfold block late zone base
  omega

/-! ### Reading a coloring from any schedule within budget -/

private def clip (a : Index g → ℕ) : Index g → ℕ := Sum.elim
  (fun x => min (start x.1 + width g) (a (.inl x))) early

private theorem lower {a : Index g → ℕ} {p : Index g → Fin 2} (ha : Separate a p)
    (hr : ∀ i, (row g i).1.1 ≤ a i) :
    (∑ i, (row g i).2) ≤ ∑ i, clip a i := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  apply Nat.add_le_add_right
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro w _
  apply window (start w) (fun i => a (.inl (w, i))) (fun i => p (.inl (w, i)))
  · intro i j h e
    exact (Prod.mk.inj (Sum.inl.inj (ha h e))).2
  · intro i
    have h := hr (.inl (w, i))
    change start w + _ ≤ _ at h
    exact le_trans (Nat.le_add_right _ _) h

private theorem clipped {a : Index g → ℕ} (hr : ∀ i, (row g i).1.1 ≤ a i) (i) :
    clip a i ≤ a i := by
  cases i with
  | inl x => exact min_le_right _ _
  | inr y => exact hr (.inr y)

private def endsAt (d : Cell g → ℕ) : Index g → ℕ := Sum.elim (fun x => last x + d x) block

private theorem offsets (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible (pack (rows g))) :
    ∃ (d : Cell g → ℕ) (p : Index g → Fin 2), (∀ x, d x ≤ width g) ∧
      Separate (fun x => first x + d x) (fun x => p (.inl x)) ∧ Separate (endsAt d) p := by
  obtain ⟨a, p, ha, hz, hr, he⟩ := tight (listsRows g) h fun _ _ h₁ h₂ =>
    (lower h₁ h₂).trans (Finset.sum_le_sum fun i _ => clipped h₂ i)
  have hc (i) : clip a i = a i := by
    apply (Finset.sum_eq_sum_iff_of_le (fun j _ => clipped hr j)).mp _ i (Finset.mem_univ _)
    exact le_antisymm (Finset.sum_le_sum fun j _ => clipped hr j) (he ▸ lower ha hr)
  let d (x : Cell g) := a (.inl x) - first x
  have hd (x) : first x + d x = a (.inl x) := Nat.add_sub_of_le (hr (.inl x))
  refine ⟨d, p, ?_, ?_, ?_⟩
  · intro x
    have he' := hc (.inl x)
    change min (start x.1 + width g) (a (.inl x)) = a (.inl x) at he'
    have := hd x
    unfold first at this
    omega
  · intro i j hij hp
    simp only [hd] at hij
    exact Sum.inl.inj (ha hij hp)
  · have hends : endsAt d = fun i => a i + 1 + (row g i).1.2 := by
      funext i
      cases i with
      | inl x =>
        change last x + d x = a (.inl x) + 1 + (last x - (first x + 1))
        have := hd x
        have := first_lt x
        omega
      | inr y =>
        have hy : early y = a (.inr y) := hc (.inr y)
        change block y = a (.inr y) + 1 + (block y - (early y + 1))
        have := early_block y
        omega
    rwa [hends]

private def Bounded (g : Net) : Prop := ∀ e ∈ g.2, e.1 < g.1.length ∧ e.2 < g.1.length

private theorem label_spec (s : Fin (width g)) : (labels g).get s = (0, 0) ∨
    (labels g).get s ∈ g.2 := by
  have := List.get_mem (labels g) s
  simpa [labels, or_comm, or_left_comm, or_assoc] using this

private theorem mark_site (hg : Bounded g) (x : Cell g) :
    ∃ y : Cell g, site y = mark x ∧ y.2.2 = x.2.2 := by
  obtain ⟨⟨v, c⟩, s, b⟩ := x
  let e := (labels g).get s
  have hu : e.1 < g.1.length := by
    rcases label_spec s with h | h
    · change ((labels g).get s).1 < _
      rw [h]
      exact Nat.zero_lt_of_lt v.isLt
    · exact (hg _ h).1
  simp only [mark, owner]
  split_ifs
  · exact ⟨((v, 0), s, b), rfl, rfl⟩
  · exact ⟨((⟨e.1, hu⟩, c), s, b), rfl, rfl⟩
  · exact ⟨((v, c), s, b), rfl, rfl⟩
  · exact ⟨((v, c), s, b), rfl, rfl⟩

private theorem offset_le {d : Cell g → ℕ} {p : Index g → Fin 2} (hg : Bounded g)
    (hd : ∀ x, d x ≤ width g) (hz : Separate (endsAt d) p) (x : Cell g)
    (hx : extra (width g) x.2.1 x.2.2 = 0) : d x ≤ if x.2.2 = 0 then 1 else 0 := by
  by_contra! h
  obtain ⟨y, hy, hb⟩ := mark_site hg x
  have h₀ := hd x
  let i : Fin (width g) := ⟨d x - 1, by split at h <;> omega⟩
  apply hz.three (i := .inl x) (j := .inr (y, i, 0)) (k := .inr (y, i, 1))
    (by simp) (by simp) (by simp)
  all_goals
    simp only [endsAt, Sum.elim_inl, Sum.elim_inr, last, block, hx, hy, hb, stop, i]
    split at h <;> split_ifs <;> omega

private def initial (g : Net) : Fin (width g) := ⟨0, by simp [width, labels]⟩

private theorem signal_le {d : Cell g → ℕ} {p : Index g → Fin 2} (hg : Bounded g)
    (hd : ∀ x, d x ≤ width g) (hz : Separate (endsAt d) p) (w : Wire g)
    (s : Fin (width g)) (hs : s.val + 1 < width g) : d (w, s, 0) ≤ 1 := by
  simpa using offset_le hg hd hz (w, s, 0) (by simp [extra, hs.ne])

private theorem propagate {d : Cell g → ℕ} {p : Index g → Fin 2} (hg : Bounded g)
    (hd : ∀ x, d x ≤ width g) (ha : Separate (fun x => first x + d x) (fun x => p (.inl x)))
    (hz : Separate (endsAt d) p) (w : Wire g) (h : d (w, initial g, 0) = 1)
    (s : Fin (width g)) (hs : s.val + 1 < width g) : d (w, s, 0) = 1 := by
  obtain ⟨s, hlt⟩ := s
  induction s with
  | zero => exact h
  | succ i ih =>
    let u : Fin (width g) := ⟨i, by omega⟩
    let v : Fin (width g) := ⟨i + 1, hlt⟩
    have hu : d (w, u, 0) = 1 := ih u.isLt (by simp only; omega)
    have hv : v.val + 1 < width g := hs
    have hp : d (w, v, 1) = 0 := by
      have := offset_le hg hd hz (w, v, 1) (by simp [extra])
      simpa using this
    change d (w, v, 0) = 1
    have hb := signal_le hg hd hz w v hv
    by_contra hn
    have h₀ : d (w, v, 0) = 0 := by omega
    apply ha.three (i := (w, u, 0)) (j := (w, v, 0)) (k := (w, v, 1))
      (by simp [u, v]) (by simp) (by simp)
    all_goals
      simp only [first, hu, hp, h₀]
      simp [origin, u, v, hlt.ne, show i + 1 + 1 ≠ width g from hv.ne, Nat.add_assoc]

private theorem readColor (hg : Bounded g) (hne : ∀ e ∈ g.2, e.1 ≠ e.2)
    (h : UnitOpenShopTransportationDelaysReleaseTimesFeasible (pack (rows g))) :
    ∃ f, ColProper f g.2 := by
  obtain ⟨d, p, hd, ha, hz⟩ := offsets h
  have hinit : (initial g).val + 1 < width g := by simp [initial, width, labels]
  have select (v : Fin g.1.length) : ∃ c : Fin 3, d ((v, c), initial g, 0) = 1 := by
    by_contra! hn
    have h₀ (c : Fin 3) : d ((v, c), initial g, 0) = 0 := by
      have := signal_le hg hd hz (v, c) _ hinit
      have := hn c
      omega
    apply hz.three (i := .inl ((v, 0), initial g, 0)) (j := .inl ((v, 1), initial g, 0))
      (k := .inl ((v, 2), initial g, 0)) (by simp) (by simp) (by simp)
    all_goals simp [endsAt, last, mark, owner, h₀, show (initial g).val = 0 from rfl]
  choose f hf using select
  refine ⟨fun v => if h : v < g.1.length then f ⟨v, h⟩ else 0, ?_⟩
  intro e he
  obtain ⟨hu, hv⟩ := hg e he
  let u : Fin g.1.length := ⟨e.1, hu⟩
  let v : Fin g.1.length := ⟨e.2, hv⟩
  simp only [hu, hv, ↓reduceDIte]
  intro hc
  change f u = f v at hc
  obtain ⟨i, hi, hi'⟩ := List.getElem_of_mem he
  let s : Fin (width g) := ⟨i + 1, by simp [width, labels]; omega⟩
  have hs : s.val + 1 < width g := by simp [s, width, labels]; omega
  have hl : (labels g)[s.val] = e := by
    change (g.2 ++ [(0, 0)])[i]'(by simp; omega) = e
    rw [List.getElem_append_left hi, hi']
  have hx := propagate hg hd ha hz (u, f u) (hf u) s hs
  have hy := propagate hg hd ha hz (v, f v) (hf v) s hs
  rw [← hc] at hy
  let x : Cell g := ((u, f u), s, 0)
  let y : Cell g := ((v, f u), s, 0)
  have hm : mark x = site x ∧ mark y = site x := by
    simp [x, y, mark, site, wire, owner, hl, u, v, show s.val ≠ 0 by simp [s]]
  have heq : endsAt d (.inl x) = late g (site x) + 1 := by
    simp only [endsAt, Sum.elim_inl, last, hm.1, show d x = 1 from hx]
    simp [extra, x, hs.ne]
  have heq' : endsAt d (.inl y) = late g (site x) + 1 := by
    simp only [endsAt, Sum.elim_inl, last, hm.2, show d y = 1 from hy]
    simp [extra, y, hs.ne]
  have huv := hne e he
  apply hz.three (i := .inl x) (j := .inl y) (k := .inr (x, initial g, 0))
    (by simp [x, y, u, v, huv]) (by simp) (by simp) (heq.trans heq'.symm)
  rw [heq]
  simp [endsAt, block, stop, x, initial]

/-! ### Scheduling a proper coloring -/

-- A chosen wire rotates its signals, putting the filler in the first slot. The pins stay
-- fixed. Give each pin the machine opposite the signal that lands beside it.
private def rotate (k : ℕ) (i : Fin k) : Fin k :=
  ⟨if i.val + 1 = k then 0 else i.val + 1, by split <;> omega⟩

private noncomputable def shift (f : ℕ → Fin 3) (w : Wire g) : Equiv.Perm (Fin (width g)) :=
  if f w.1 = w.2 then Equiv.ofBijective (rotate (width g))
    (Finite.injective_iff_bijective.mp (by
      intro i j h
      have := congrArg Fin.val h
      simp only [rotate] at this
      split_ifs at this <;> omega))
  else Equiv.refl _

private def side (f : ℕ → Fin 3) (w : Wire g) (s : Fin (width g)) : Fin 2 :=
  if f w.1 = w.2 then 1
  else if s.val = 0 then if w.2 = f w.1 + 1 then 0 else 1
  else if w.1.val = ((labels g).get s).2 then 0 else 1

private noncomputable def lane (f : ℕ → Fin 3) (x : Cell g) : Fin 2 :=
  if x.2.2 = 0 then side f x.1 x.2.1 else 1 - side f x.1 ((shift f x.1).symm x.2.1)

private noncomputable def pos (f : ℕ → Fin 3) (x : Cell g) :=
  if x.2.2 = 0 then shift f x.1 x.2.1 else x.2.1

private noncomputable def beginAt (f : ℕ → Fin 3) (x : Cell g) := start x.1 + (pos f x).val

private def finishOffset (f : ℕ → Fin 3) (x : Cell g) :=
  if x.2.2 = 0 then
    if x.2.1.val + 1 = width g then width g + 1 + (if f x.1.1 = x.1.2 then 0 else x.2.1.val)
    else if f x.1.1 = x.1.2 then 1 else 0
  else 0

private def finishAt (f : ℕ → Fin 3) (x : Cell g) := late g (mark x) + finishOffset f x

private theorem schedule_cell (f : ℕ → Fin 3) (x : Cell g) :
    first x ≤ beginAt f x ∧ finishAt f x = beginAt f x + 1 + (row g (.inl x)).1.2 := by
  have h := first_lt x
  change first x ≤ beginAt f x ∧ finishAt f x = beginAt f x + 1 + (last x - (first x + 1))
  unfold first last origin extra at h ⊢
  simp only [beginAt, pos, shift, finishAt, finishOffset]
  split_ifs at * <;> (try simp only [Equiv.ofBijective_apply, rotate, Equiv.refl_apply]) <;>
    (try split_ifs) <;> omega

private theorem main_sep (f : ℕ → Fin 3) : Separate (beginAt (g := g) f) (lane f) := by
  rintro ⟨w, i, b⟩ ⟨v, j, c⟩ he hp
  simp only [beginAt, start, base, add_assoc, add_right_inj] at he
  obtain ⟨hw, hs⟩ := radix (pos f (w, i, b)).isLt (pos f (v, j, c)).isLt he
  obtain rfl := wire_inj hw
  replace hs := Fin.ext hs
  fin_cases b <;> fin_cases c <;>
    simp only [Fin.zero_eta, Fin.mk_one, pos, lane, one_ne_zero, ↓reduceIte, Prod.mk.injEq,
      and_true, true_and, Equiv.apply_eq_iff_eq] at hs hp ⊢
  · exact hs
  · subst j
    rw [Equiv.symm_apply_apply] at hp
    omega
  · subst i
    rw [Equiv.symm_apply_apply] at hp
    omega
  · exact hs

private theorem main_sum (f : ℕ → Fin 3) :
    (∑ x : Cell g, beginAt f x) = ∑ x : Cell g, (start x.1 + x.2.1.val) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, beginAt, pos, ite_true, one_ne_zero,
    ite_false, Finset.sum_add_distrib]
  simp only [Equiv.sum_comp (shift f _) (fun i => i.val)]

private theorem late_eq {a b i j : ℕ} (hi : i < 3 * width g + 2) (hj : j < 3 * width g + 2)
    (h : late g a + i = late g b + j) : a = b ∧ i = j := by
  simp only [late, zone, add_assoc, add_right_inj] at h
  exact radix hi hj h

private theorem stop_lt (y : Guard g) :
    stop (width g) y.1.2.2 y.2.1 y.2.2 < 3 * width g + 2 := by
  unfold stop
  split_ifs <;> omega

private theorem finish_lt (f : ℕ → Fin 3) (x : Cell g) : finishOffset f x < 3 * width g + 2 := by
  unfold finishOffset
  split_ifs <;> omega

private theorem guard_sep : Separate (block (g := g)) (fun y => y.2.2) := by
  rintro ⟨x, i, b⟩ ⟨y, j, c⟩ he hp
  obtain ⟨h, h'⟩ := late_eq (stop_lt (x, i, b)) (stop_lt (y, j, c)) he
  obtain rfl := site_inj h
  change b = c at hp
  subst c
  simp only [stop] at h'
  split_ifs at h' <;> simp <;> omega

private theorem main_guard (f : ℕ → Fin 3) (x : Cell g) (y : Guard g)
    (h : finishAt f x = block y) (hp : lane f x = y.2.2) : False := by
  obtain ⟨he, ht⟩ := late_eq (finish_lt f x) (stop_lt y) h
  have hb := (addr_inj (i := x.2) (j := y.1.2) he).2
  rw [← hb, ← hp] at ht
  unfold finishOffset at ht
  by_cases h₀ : x.2.2 = 0
  · simp only [h₀, ↓reduceIte, lane, stop] at ht
    by_cases hx : f x.1.1 = x.1.2
    · simp [side, hx] at ht
      split_ifs at ht <;> omega
    · simp only [hx, ↓reduceIte] at ht
      split_ifs at ht <;> omega
  · simp [stop, h₀] at ht

private theorem vertex_sides : ∀ a b c : Fin 3, b ≠ a → c ≠ a →
    (if b = a + 1 then (0 : Fin 2) else 1) = (if c = a + 1 then 0 else 1) → b = c := by
  decide

private theorem edge_sides {f : ℕ → Fin 3} (hf : ColProper f g.2) (s : Fin (width g))
    {v w : ℕ} (hne : v ≠ w)
    (h : (if v = ((labels g).get s).2 then ((labels g).get s).1 else v) =
      (if w = ((labels g).get s).2 then ((labels g).get s).1 else w)) :
    s.val + 1 ≠ width g ∧ f v ≠ f w ∧
      (v = ((labels g).get s).2 ↔ w ≠ ((labels g).get s).2) := by
  have nonzero : (labels g).get s ≠ (0, 0) := by
    intro h₀
    rw [h₀] at h
    split_ifs at h <;> simp only at * <;> omega
  have he := (label_spec s).resolve_left nonzero
  have hlast : s.val + 1 ≠ width g := by
    intro hs
    apply nonzero
    obtain ⟨i, hi⟩ := s
    simp only [width, labels, List.length_cons, List.length_append, List.length_nil] at hs
    have hi' : i = g.2.length + 1 := by omega
    subst i
    change (g.2 ++ [(0, 0)])[g.2.length]'(by simp) = _
    simp
  refine ⟨hlast, ?_⟩
  have hne' := hf _ he
  split_ifs at h <;> grind

private theorem finish_sep {f : ℕ → Fin 3} (hf : ColProper f g.2) :
    Separate (finishAt (g := g) f) (lane f) := by
  rintro ⟨⟨v, c⟩, i⟩ ⟨⟨w, d⟩, j⟩ h hp
  obtain ⟨h₁, ht⟩ := late_eq (finish_lt f ((v, c), i)) (finish_lt f ((w, d), j)) h
  obtain ⟨hm, rfl⟩ := addr_inj (i := i) (j := j) h₁
  obtain ⟨s, b⟩ := i
  by_cases hb : b = 0
  · subst b
    simp only [owner, Fin.val_zero, ↓reduceIte] at hm
    simp only [lane, side, finishOffset, ↓reduceIte] at ht hp
    by_cases hs : s.val = 0
    · simp only [hs, ↓reduceIte] at hm
      have hv : v = w := by unfold num at hm; omega
      subst w
      have hs' : s.val + 1 ≠ width g := by simp [width, labels, hs]
      simp only [hs', ↓reduceIte] at ht
      simp only [hs, ↓reduceIte] at hp
      by_cases hc : f v = c
      · have hcd : c = d := by simpa [hc] using ht
        rw [hcd]
      · by_cases hd : f v = d
        · have hdc : d = c := by simpa [hd] using ht
          rw [hdc]
        · simp only [hc, hd, ↓reduceIte] at hp
          rw [vertex_sides _ _ _ (Ne.symm hc) (Ne.symm hd) hp]
    · simp only [hs, ↓reduceIte] at hm
      obtain ⟨he, hd⟩ := radix c.isLt d.isLt hm
      obtain rfl := Fin.ext hd
      by_cases hv : v = w
      · subst w; rfl
      obtain ⟨hs', hne, he'⟩ := edge_sides hf s (fun h => hv (Fin.ext h)) he
      simp only [hs', hs, ↓reduceIte] at ht hp
      split_ifs at ht hp <;> grind
  · simp only [owner, show b.val ≠ 0 by omega, ↓reduceIte] at hm
    exact Prod.ext (wire_inj (g := g) (u := (v, c)) (v := (w, d)) hm) rfl

private theorem writeColor {f : ℕ → Fin 3} (hf : ColProper f g.2) :
    UnitOpenShopTransportationDelaysReleaseTimesFeasible (pack (rows g)) := by
  have before (y : Guard g) (x : Cell g) : early y < beginAt f x := by
    have := early_lt y
    unfold beginAt start base
    omega
  have hlate (i : Index g) (t : ℕ) : Sum.elim (beginAt f) early i < late g t := by
    cases i with
    | inl x => exact start_lt x.1 (pos f x) t
    | inr y => exact (before y y.1).trans (start_lt _ _ _)
  apply realize (listsRows g) (Sum.elim (beginAt f) early) (Sum.elim (finishAt f) block)
    (Sum.elim (lane f) (fun y => y.2.2))
  · rintro (x | x) (y | y) h hp
    · exact congrArg Sum.inl (main_sep f h hp)
    · exact ((before y x).ne h.symm).elim
    · exact ((before x y).ne h).elim
    · obtain ⟨h₁, h₂⟩ := radix x.2.1.isLt y.2.1.isLt h
      exact congrArg Sum.inr (Prod.ext (site_inj h₁) (Prod.ext (Fin.ext h₂) hp))
  · rintro (x | x) (y | y) h hp
    · exact congrArg Sum.inl (finish_sep hf h hp)
    · exact (main_guard f x y h hp).elim
    · exact (main_guard f y x h.symm hp.symm).elim
    · exact congrArg Sum.inr (guard_sep h hp)
  · rintro i (x | y)
    · exact lt_of_lt_of_le (hlate i (mark x)) (Nat.le_add_right _ _)
    · exact lt_of_lt_of_le (hlate i (site y.1)) (Nat.le_add_right _ _)
  · rintro (x | y)
    · exact (schedule_cell f x).1
    · exact le_rfl
  · rintro (x | y)
    · exact (schedule_cell f x).2
    · exact (Nat.add_sub_of_le (early_block y)).symm
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    exact congrArg (· + ∑ y : Guard g, early y) (main_sum (g := g) f)

/-! ### Computing the table -/

open PolyRaw (fst snd const pair natAdd natMul natSub)

private theorem polyProduct [BitstringEncoding I] [BitstringEncoding A] [BitstringEncoding B]
    {l : I → List A} {r : I → List B} (hl : PolyRaw l) (hr : PolyRaw r) :
    PolyRaw (fun i => (l i).product (r i)) :=
  hl.listFlatMap (f := fun i a => (r i).map (a, ·))
    ((fst.comp hr).listMap (f := fun p b => (p.2, b)) (pair (fst.comp snd) snd))

-- The first field of the PARTITION reduction to SUBSET-SUM is the sum of the list.
private theorem polySum : PolyRaw (fun l : List ℕ => l.sum) :=
  ⟨fun x => FrameLoop.firstFrame (Partition.reduceToSubsetSum x),
    Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp FrameLoop.polyFirstFrame,
    fun l => by simp [Partition.reduceToSubsetSum, bitDecode_bitEncode, encodeSS]⟩

private theorem polyPack : PolyRaw pack :=
  pair (PolyRaw.id.listMap (f := fun (_ : List Row) r => r.1) (snd.comp fst))
    ((PolyRaw.id.listMap (f := fun (_ : List Row) r => r.2 + (r.1.2 + 2))
      (natAdd (snd.comp snd) (natAdd (snd.comp (fst.comp snd)) (const 2)))).comp polySum)

section Arithmetic

variable [BitstringEncoding I] {a b i j k n u v w c s : I → ℕ}

private theorem branch (ha : PolyRaw a) (hb : PolyRaw b) (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun x => if a x = b x then i x else j x) :=
  (PolyRaw.ite ((pair ha hb).comp PolyRaw.natEq) hi hj).congr fun x => by simp

private theorem polyNum (hv : PolyRaw v) (hc : PolyRaw c) : PolyRaw (fun x => num (v x) (c x)) :=
  natAdd (natMul hv (const 3)) hc

private theorem polyAddr (hk : PolyRaw k) (hw : PolyRaw w) (hs : PolyRaw s) (hb : PolyRaw b) :
    PolyRaw (fun x => addr (k x) (w x) (s x) (b x)) :=
  natAdd (natMul (natAdd (natMul hw hk) hs) (const 2)) hb

private theorem polyBase (hn : PolyRaw n) (hk : PolyRaw k) (hw : PolyRaw w) :
    PolyRaw (fun x => base (n x) (k x) (w x)) :=
  natAdd (natMul (natMul (natMul (natMul hn (const 3)) hk) (const 2)) hk) (natMul hw hk)

private theorem polyZone (hn : PolyRaw n) (hk : PolyRaw k) (hi : PolyRaw i) :
    PolyRaw (fun x => zone (n x) (k x) (i x)) :=
  natAdd (polyBase hn hk (natMul hn (const 3))) (natMul hi (natAdd (natMul (const 3) hk) (const 2)))

private theorem polyEntry (ha : PolyRaw a) (hb : PolyRaw b) (hi : PolyRaw i) :
    PolyRaw (fun x => entry (a x) (b x) (i x)) :=
  pair (pair ha (natSub hb (natAdd ha (const 1)))) hi

private theorem polyMain {r : I → ℕ} (hn : PolyRaw n) (hk : PolyRaw k) (hv : PolyRaw v)
    (hc : PolyRaw c) (hu : PolyRaw u) (hr : PolyRaw r) (hs : PolyRaw s) (hb : PolyRaw b) :
    PolyRaw (fun x => mainRow (n x) (k x) ((v x, c x), ((u x, r x), s x), b x)) := by
  have ho := branch hb (const 0) (branch hs (const 0) (polyNum hv (const 0))
    (polyNum (branch hv hr hu hv) hc)) (polyNum hv hc)
  have hstart := polyBase hn hk (polyNum hv hc)
  have hdest := polyZone hn hk (polyAddr hk ho hs hb)
  have hrel := branch hb (const 0) (branch (natAdd hs (const 1)) hk (const 0) hs) hs
  have hex := branch hb (const 0)
    (branch (natAdd hs (const 1)) hk (natAdd hk (const 1)) (const 0)) (const 0)
  exact polyEntry (natAdd hstart hrel) (natAdd hdest hex) (natAdd hstart hs)

private theorem polyGuard {x : I → Key} (hn : PolyRaw n) (hk : PolyRaw k) (hx : PolyRaw x)
    (hi : PolyRaw i) (hj : PolyRaw j) :
    PolyRaw (fun t => guardRow (n t) (k t) (x t, i t, j t)) := by
  have hb := hx.comp PolyRaw.snd_snd
  have ht := polyAddr hk (polyNum (hx.comp (fst.comp fst)) (hx.comp (fst.comp snd)))
    (hx.comp (snd.comp (fst.comp snd))) hb
  have hstop := branch hb (const 0) (branch hi (const 0)
    (branch hj (const 1) (natAdd (natMul (const 3) hk) (const 1)) (const 1))
    (natAdd hi (const 1))) (natAdd hi (const 1))
  have ha := natAdd (natMul ht hk) hi
  exact polyEntry ha (natAdd (polyZone hn hk ht) hstop) ha

end Arithmetic

private theorem polyRows : PolyRaw rows := by
  have hl : PolyRaw labels := PolyRaw.cons (const (0, 0)) (PolyRaw.append snd (const [(0, 0)]))
  have hk : PolyRaw width := hl.comp PolyRaw.length
  have hn : PolyRaw (fun g : Net => g.1.length) := fst.comp PolyRaw.length
  have hx : PolyRaw keys := polyProduct
    (polyProduct (fst.comp PolyRaw.rangeLength) (const (List.range 3)))
    (polyProduct (hl.comp PolyRaw.zipIdx) (const (List.range 2)))
  have hy := polyProduct hx (polyProduct (hl.comp PolyRaw.rangeLength) (const (List.range 2)))
  apply PolyRaw.append
    (hx.listMap (f := fun g => mainRow g.1.length (width g)) _)
    (hy.listMap (f := fun g => guardRow g.1.length (width g)) _)
  · exact polyMain (fst.comp hn) (fst.comp hk) (snd.comp (fst.comp fst))
      (snd.comp (fst.comp snd)) (snd.comp (snd.comp (fst.comp (fst.comp fst))))
      (snd.comp (snd.comp (fst.comp (fst.comp snd)))) (snd.comp (snd.comp (fst.comp snd)))
      (snd.comp PolyRaw.snd_snd)
  · exact polyGuard (fst.comp hn) (fst.comp hk) PolyRaw.snd_fst
      (snd.comp PolyRaw.snd_fst) (snd.comp PolyRaw.snd_snd)

open GraphColoring.Hardness GraphColoring.Transducer

-- Use the unary graph string twice, not the value of an arbitrary binary vertex count.
-- Its length covers the old vertices and each edge contributes at least two bits, enough
-- in two copies for the three new vertices in the coloring transducer's gadget.
private def net (x : List Bool) : Net :=
  (x ++ x, (bitDecode (α := GraphColoring.GraphColoringInstance) (convF x)).elim [] (·.2.1))

private theorem polyNet : PolyRaw net := by
  have h := PolyRaw.decodeElim
    (polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      polyCanonical_nat))
    (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat (FrameLoop.polyDecodable_prod
      (FrameLoop.polyDecodable_list (FrameLoop.polyDecodable_prod FrameLoop.polyDecodable_nat
        FrameLoop.polyDecodable_nat)) FrameLoop.polyDecodable_nat)) PolyRaw.snd_fst []
  exact pair (PolyRaw.append PolyRaw.id PolyRaw.id) (PolyRaw.of_bits (isPolyTime_convF.comp h))

private theorem vertices_le (n : ℕ) (es : List (ℕ × ℕ)) :
    (target n es).1 ≤ (encodeE n es ++ encodeE n es).length := by
  have h : 2 * es.length ≤ (edgeBits es).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_replicate, List.length_nil] at *
      omega
  simp only [target, encodeE_eq, List.length_append, List.length_cons, List.length_replicate]
  omega

private def reduce (x : List Bool) := bitEncode (pack (rows (net (reduceCol x))))

private theorem polyReduce : IsPolyTime reduce :=
  (isPolyTime_reduceCol.comp (polyNet.comp (polyRows.comp polyPack)).isPolyTime).comp
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode

private theorem correct (x : List Bool) : Cslib.CookLevin.satDec x =
    unitOpenShopTransportationDelaysReleaseTimesDec (reduce x) := by
  obtain ⟨n, es, he, hb⟩ := reduceCol_range x
  have hw := wellFormed_target (n := n) (es := es) fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  have ht (e) (h : e ∈ (target n es).2.1) :
      e.1 < (target n es).1 ∧ e.2 < (target n es).1 ∧ e.1 ≠ e.2 :=
    ⟨(hw.2 e h).1, (hw.2 e h).2.1, (hw.2 e h).2.2.1⟩
  let g : Net := (encodeE n es ++ encodeE n es, (target n es).2.1)
  have hg : Bounded g := fun e h => ⟨(ht e h).1.trans_le (vertices_le n es),
    (ht e h).2.1.trans_le (vertices_le n es)⟩
  have hn : net (encodeE n es) = g := by
    simp only [net, convF_encodeE, bitDecode_bitEncode, Option.elim, g]
  rw [satDec_eq_col3Dec_reduceCol, reduce, he, ← graphColoringDec_target hb, hn]
  apply Bool.eq_iff_iff.mpr
  simp only [GraphColoring.graphColoringDec, unitOpenShopTransportationDelaysReleaseTimesDec,
    bitDecode_bitEncode, decide_eq_true_eq, hw, true_and]
  change (edgeGraph (target n es).1 (target n es).2.1).Colorable 3 ↔ _
  rw [colorable_iff_exists_colProper ht, WellFormed, true_and]
  exact ⟨fun ⟨_, hf⟩ => writeColor (g := g) hf, readColor hg fun e h => (ht e h).2.2⟩

/-- **SAT reduces to OPEN SHOP WITH TRANSPORTATION DELAYS `O2|p_ij=1;t_i;r_i|∑ C_i`.** The
reduction is polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Brucker, Cheng, Knust and Shakhlevich (2004); Brucker and
Knust, scheduling classification, class `o_tra`. -/
public theorem satDec_polyManyOneRed_unitOpenShopTransportationDelaysReleaseTimes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec unitOpenShopTransportationDelaysReleaseTimesDec :=
  ⟨reduce, polyReduce, correct⟩

end MetaMathlibExt.Complexity.NPComplete.UnitOpenShopTransportationDelaysReleaseTimes
