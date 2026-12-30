/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.PyramidSolitaireDefs

import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.MonotoneThreeSat
import CSLibExt.Computability.Complexity.SatVerifierTM
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# A polynomial-time reduction from SAT to generalized Pyramid Solitaire

`satDec_polyManyOneRed_pyramidSolitaire` reduces SAT to monotone 3-SAT and then constructs
an even-rank deck. Each variable has two controller cards and only one early stock match.
Each clause has three occurrence cards and only two late matches. A winning play must remove
one occurrence per clause early, after removing its controller. Conversely, choosing a true
occurrence in each clause determines a winning schedule.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire


private def Covers (y x : (ℕ × ℕ)) : Prop :=
  y.1 + 1 = x.1 ∧ (y.2 = x.2 ∨ y.2 = x.2 + 1)

private theorem mem_positions_iff {i : PyramidSolitaireInstance} {x : (ℕ × ℕ)} :
    x ∈ positions i ↔ x.1 + x.2 < layers i := by
  simp [positions, and_assoc]
  omega

private theorem covers_mem {i : PyramidSolitaireInstance} {x y : (ℕ × ℕ)}
    (hx : x ∈ positions i) (h : Covers y x) : y ∈ positions i := by
  rw [mem_positions_iff] at hx ⊢
  rcases h with ⟨hj, h | h⟩ <;> omega

private theorem exposed_iff {R : Finset (ℕ × ℕ)} {x : (ℕ × ℕ)} :
    Exposed R x ↔ ∀ y ∈ R, ¬ Covers y x := by
  constructor
  · intro hx y hy hc
    rcases hx with h | ⟨hl, hr⟩
    · unfold Covers at hc
      omega
    · rcases hc with ⟨hj, hp | hp⟩
      · have he : y = (x.1 - 1, x.2) := Prod.ext (by omega) hp
        exact hl (he ▸ hy)
      · have he : y = (x.1 - 1, x.2 + 1) := Prod.ext (by omega) hp
        exact hr (he ▸ hy)
  · intro h
    by_cases hz : x.1 = 0
    · exact Or.inl hz
    · exact Or.inr ⟨fun hy => h _ hy ⟨by simp; omega, Or.inl rfl⟩,
        fun hy => h _ hy ⟨by simp; omega, Or.inr rfl⟩⟩

private structure Timed (i : PyramidSolitaireInstance) (R : Finset (ℕ × ℕ)) (t : ℕ)
    (f : (ℕ × ℕ) → ℕ) : Prop where
  bounded : ∀ x ∈ positions i, x ∉ R → f x < t
  mate : ∀ x ∈ positions i, x ∉ R →
    Matches i (card i x).1 (stockCard i (f x)).1
  injective : ∀ x ∈ positions i, x ∉ R → ∀ y ∈ positions i, y ∉ R → f x = f y → x = y
  before : ∀ x ∈ positions i, x ∉ R → ∀ y, Covers y x → y ∉ R ∧ f y < f x

private theorem play_to_times {i : PyramidSolitaireInstance}
    (heven : i.1 % 2 = 0)
    (hlow : ∀ x ∈ positions i, 2 * (card i x).1 ≤ i.1)
    {s : Finset (ℕ × ℕ) × ℕ}
    (h : Relation.ReflTransGen (Move i) (positions i, 0) s) :
    s.1 ⊆ positions i ∧ ∃ f, Timed i s.1 s.2 f := by
  induction h with
  | refl =>
    refine ⟨fun _ hx => hx, fun _ => 0, ⟨?_, ?_, ?_, ?_⟩⟩
    all_goals intro x hx hnot; exact (hnot hx).elim
  | @tail s u _ hm ih =>
    obtain ⟨hsub, f, hf⟩ := ih
    cases hm with
    | pair hxy hx hy hex hey hm ht =>
      have ha := hlow _ (hsub hx)
      have hb := hlow _ (hsub hy)
      simp only [Matches, heven, ite_true] at hm
      omega
    | king hx hex hk ht =>
      simp [IsKing, heven] at hk
    | discard ht =>
      refine ⟨hsub, f, ⟨?_, hf.mate, hf.injective, hf.before⟩⟩
      intro x hx hn
      exact Nat.lt_succ_of_lt (hf.bounded x hx hn)
    | @stock R t z hz he hm ht =>
      have hzp := hsub hz
      let g := Function.update f z t
      have g_same : ∀ x, x ∉ R → g x = f x := fun x hx =>
        Function.update_of_ne (fun (e : x = z) => hx (e.symm ▸ hz)) _ _
      refine ⟨fun x hx => hsub (Finset.mem_of_mem_erase hx), g, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro x hx hn
        by_cases e : x = z
        · subst x
          simp [g]
        · have hn' : x ∉ R := fun hR => hn (Finset.mem_erase.mpr ⟨e, hR⟩)
          rw [g_same x hn']
          exact Nat.lt_succ_of_lt (hf.bounded x hx hn')
      · intro x hx hn
        by_cases e : x = z
        · subst x
          simpa [g] using hm
        · have hn' : x ∉ R := fun hR => hn (Finset.mem_erase.mpr ⟨e, hR⟩)
          simpa [g_same x hn'] using hf.mate x hx hn'
      · intro x hx hn y hy hyn eq
        by_cases ex : x = z
        · subst x
          by_contra ey
          have hy' : y ∉ R := fun hR => hyn (Finset.mem_erase.mpr ⟨Ne.symm ey, hR⟩)
          have hb := hf.bounded y hy hy'
          simp [g, Function.update_of_ne (Ne.symm ey)] at eq
          omega
        · have hx' : x ∉ R := fun hR => hn (Finset.mem_erase.mpr ⟨ex, hR⟩)
          rw [g_same x hx'] at eq
          by_cases ey : y = z
          · subst y
            have hb := hf.bounded x hx hx'
            simp [g] at eq
            omega
          · have hy' : y ∉ R := fun hR => hyn (Finset.mem_erase.mpr ⟨ey, hR⟩)
            rw [g_same y hy'] at eq
            exact hf.injective x hx hx' y hy hy' eq
      · intro x hx hn y hc
        by_cases e : x = z
        · subst x
          have hy : y ∉ R := fun hy => (exposed_iff.mp he y hy) hc
          refine ⟨fun h => hy (Finset.mem_of_mem_erase h), ?_⟩
          simpa [g_same y hy, g] using hf.bounded y (covers_mem hzp hc) hy
        · have hx' : x ∉ R := fun hR => hn (Finset.mem_erase.mpr ⟨e, hR⟩)
          obtain ⟨hy, ht⟩ := hf.before x hx hx' y hc
          exact ⟨fun h => hy (Finset.mem_of_mem_erase h), by simpa [g_same y hy, g_same x hx']⟩

private theorem times_to_play {i : PyramidSolitaireInstance} {f : (ℕ × ℕ) → ℕ}
    (hf : Timed i ∅ (stockSize i) f) : PyramidSolitaireFeasible i := by
  classical
  let remaining (t : ℕ) := (positions i).filter fun x => t ≤ f x
  have play : ∀ t ≤ stockSize i,
      Relation.ReflTransGen (Move i) (positions i, 0) (remaining t, t) := by
    intro t
    induction t with
    | zero => intro _; simpa [remaining] using Relation.ReflTransGen.refl
    | succ t ih =>
      intro ht
      have hprefix := ih (by omega)
      by_cases h : ∃ x ∈ positions i, f x = t
      · obtain ⟨x, hx, he⟩ := h
        have hr : x ∈ remaining t := Finset.mem_filter.mpr ⟨hx, he.ge⟩
        have hex : Exposed (remaining t) x := exposed_iff.mpr fun y hy hc => by
          have hlt := (hf.before x hx (by simp) y hc).2
          have hle := (Finset.mem_filter.mp hy).2
          omega
        have hm := hf.mate x hx (by simp)
        rw [he] at hm
        have er : (remaining t).erase x = remaining (t + 1) := by
          ext y
          simp only [Finset.mem_erase, remaining, Finset.mem_filter]
          constructor
          · rintro ⟨hne, hy, hge⟩
            refine ⟨hy, ?_⟩
            by_contra hbad
            exact hne (hf.injective y hy (by simp) x hx (by simp) (by omega))
          · rintro ⟨hy, hge⟩
            exact ⟨fun e => by subst y; omega, hy, by omega⟩
        rw [← er]
        exact hprefix.tail (Move.stock hr hex hm (by omega))
      · have er : remaining t = remaining (t + 1) := by
          ext x
          simp only [remaining, Finset.mem_filter]
          exact ⟨fun ⟨hx, hle⟩ => ⟨hx, by
              have hne : f x ≠ t := fun e => h ⟨x, hx, e⟩
              omega⟩,
            fun ⟨hx, hle⟩ => ⟨hx, by omega⟩⟩
        rw [← er]
        exact hprefix.tail (Move.discard (by omega))
  have e : remaining (stockSize i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hp, ht⟩ := Finset.mem_filter.mp hx
    exact (Nat.not_lt_of_ge ht) (hf.bounded x hp (by simp))
  simpa [PyramidSolitaireFeasible, e] using play (stockSize i) le_rfl

/-! ### Geometry of the reduction -/

private abbrev Literal := ℕ × Bool

private def occurrences (m : ℕ) := 3 * m

private def depth (m : ℕ) := occurrences m + 1

private def width (m : ℕ) := 2 * depth m + 1

private def side (m : ℕ) := (2 * occurrences m + 1) * width m + depth m + 2

private def capacity (m : ℕ) := m + occurrences m + side m * side m

private def block (a : Literal) := 2 * a.1 + a.2.toNat

private def controller (m : ℕ) (a : Literal) : (ℕ × ℕ) :=
  (1, width m * block a + depth m)

private def literalPos (m : ℕ) (lit : ℕ → Literal) (j : ℕ) : (ℕ × ℕ) :=
  (depth m + 1, width m * block (lit j) + j)

/-- A card at `y` must be removed before a card at `x` in its covering cone. -/
private def Above (y x : (ℕ × ℕ)) : Prop :=
  y.1 ≤ x.1 ∧ x.2 ≤ y.2 ∧ y.2 + y.1 ≤ x.2 + x.1

private theorem above_trans {x y z : (ℕ × ℕ)} (hxy : Above x y) (hyz : Above y z) :
    Above x z :=
  ⟨hxy.1.trans hyz.1, hyz.2.1.trans hxy.2.1, hxy.2.2.trans hyz.2.2⟩

private theorem covers_above {x y : (ℕ × ℕ)} (h : Covers y x) : Above y x := by
  rcases h with ⟨h, e | e⟩ <;> exact ⟨by omega, by omega, by omega⟩

private theorem ancestor_before {i : PyramidSolitaireInstance} {f : (ℕ × ℕ) → ℕ}
    (hf : Timed i ∅ (stockSize i) f) {x y : (ℕ × ℕ)} (hx : x ∈ positions i)
    (ha : Above y x) (hlt : y.1 < x.1) : f y < f x := by
  induction hrow : x.1 generalizing x with
  | zero => omega
  | succ n ih =>
    let p := if y.2 = x.2 then x.2 else x.2 + 1
    let z : (ℕ × ℕ) := (n, p)
    have hcover : Covers z x := by
      refine ⟨hrow.symm, ?_⟩
      dsimp [z, p]
      split <;> simp
    have hb := (hf.before x hx (by simp) z hcover).2
    have haz : Above y z := by
      obtain ⟨_, hp, hsum⟩ := ha
      dsimp [Above, z, p]
      split <;> omega
    by_cases hy : y.1 = n
    · have he : y = z := by
        apply Prod.ext hy
        have hs := haz.2.2
        rw [hy] at hs
        exact le_antisymm (Nat.le_of_add_le_add_right hs) haz.2.1
      simpa [he] using hb
    · exact (ih (covers_mem hx hcover) haz (by change y.1 < n; omega) rfl).trans hb

private theorem block_lt {m : ℕ} {a : Literal} (h : a.1 < occurrences m) :
    block a < 2 * occurrences m := by
  rcases a with ⟨v, b⟩
  cases b <;> simp [block, Bool.toNat] <;> omega

private theorem block_injective : Function.Injective block := by
  rintro ⟨v, b⟩ ⟨w, c⟩ h
  cases b <;> cases c <;> simp [block, Bool.toNat] at h ⊢ <;> omega

private theorem column_div (m b d : ℕ) (hd : d < width m) :
    (width m * b + d) / width m = b := by
  rw [Nat.mul_add_div (by omega : 0 < width m), Nat.div_eq_of_lt hd, Nat.add_zero]

private theorem column_mod (m b d : ℕ) (hd : d < width m) :
    (width m * b + d) % width m = d := by
  simp [Nat.mod_eq_of_lt hd]

private theorem width_pos (m : ℕ) : 0 < width m := by
  simp [width]

private theorem depth_lt_width (m : ℕ) : depth m < width m := by
  unfold width
  omega

private theorem column_bound {m b d : ℕ} (hb : b < 2 * occurrences m)
    (hd : d < width m) : width m * b + d < (2 * occurrences m + 1) * width m := by
  have h := Nat.mul_le_mul_left (width m) (show b + 1 ≤ 2 * occurrences m + 1 by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (width m) (2 * occurrences m + 1)] at h
  omega

private theorem controller_inside {m : ℕ} {a : Literal} (h : a.1 < occurrences m) :
    (controller m a).1 + (controller m a).2 < side m := by
  have hb := column_bound (block_lt h) (depth_lt_width m)
  simp only [controller, side]
  omega

private theorem literal_inside {m j : ℕ} {lit : ℕ → Literal} (hj : j < occurrences m)
    (hv : (lit j).1 < occurrences m) :
    (literalPos m lit j).1 + (literalPos m lit j).2 < side m := by
  have hd : j < width m := by unfold width depth; omega
  have hb := column_bound (block_lt hv) hd
  simp only [literalPos, side]
  omega

private theorem controller_over_literal {m j : ℕ} {lit : ℕ → Literal}
    (hj : j < occurrences m) :
    Above (controller m (lit j)) (literalPos m lit j) := by
  simp only [Above, controller, literalPos, depth]
  omega

private theorem unique_controller_over_literal {m j : ℕ} {lit : ℕ → Literal} {a : Literal}
    (hj : j < occurrences m) (h : Above (controller m a) (literalPos m lit j)) :
    a = lit j := by
  apply block_injective
  have hw := width_pos m
  have hd : j < depth m := by unfold depth; omega
  simp only [Above, controller, literalPos] at h
  rcases lt_trichotomy (block a) (block (lit j)) with hlt | he | hgt
  · have hle := Nat.mul_le_mul_left (width m) (show block a + 1 ≤ block (lit j) by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    have := h.2.1
    have := depth_lt_width m
    omega
  · exact he
  · have hle := Nat.mul_le_mul_left (width m) (show block (lit j) + 1 ≤ block a by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle
    have := h.2.2
    have hh : depth m < width m := depth_lt_width m
    omega

private def squareIndex (m : ℕ) (x : (ℕ × ℕ)) : ℕ := side m * x.1 + x.2

private theorem squareIndex_lt {m : ℕ} {x : (ℕ × ℕ)} (h : x.1 + x.2 < side m) :
    squareIndex m x < side m * side m := by
  have hle := Nat.mul_le_mul_left (side m) (show x.1 + 1 ≤ side m by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hle
  unfold squareIndex
  omega

private theorem squareIndex_order {m : ℕ} {x y : (ℕ × ℕ)}
    (hy : y.2 < side m) (hlt : y.1 < x.1) :
    squareIndex m y < squareIndex m x := by
  have hle := Nat.mul_le_mul_left (side m) (show y.1 + 1 ≤ x.1 by omega)
  simp only [Nat.mul_add, Nat.mul_one] at hle
  unfold squareIndex
  omega

private theorem squareIndex_inj {m : ℕ} {x y : (ℕ × ℕ)}
    (hx : x.2 < side m) (hy : y.2 < side m) (h : squareIndex m x = squareIndex m y) : x = y := by
  have hr : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with hlt | he | hgt
    · exact (ne_of_lt (squareIndex_order hx hlt) h).elim
    · exact he
    · exact (ne_of_lt (squareIndex_order hy hgt) h.symm).elim
  exact Prod.ext hr (by simpa [squareIndex, hr] using h)

private def fillerCard (m : ℕ) (x : (ℕ × ℕ)) : (ℕ × ℕ) :=
  (m + occurrences m + squareIndex m x + 1, 0)

private def controllerCard (m : ℕ) (a : Literal) : (ℕ × ℕ) :=
  (m + a.1 + 1, a.2.toNat)

private def literalCard (j : ℕ) : (ℕ × ℕ) := (j / 3 + 1, j % 3)

private def readBoard (m : ℕ) (lit : ℕ → Literal) (x : (ℕ × ℕ)) : (ℕ × ℕ) :=
  let b := x.2 / width m
  let d := x.2 % width m
  if x.1 = 1 ∧ d = depth m ∧ b < 2 * occurrences m then
    (m + b / 2 + 1, b % 2)
  else if x.1 = depth m + 1 ∧ d < occurrences m ∧ b = block (lit d) then
    literalCard d
  else fillerCard m x

private theorem read_controller {m : ℕ} {lit : ℕ → Literal} {a : Literal}
    (ha : a.1 < occurrences m) :
    readBoard m lit (controller m a) = controllerCard m a := by
  have hd := depth_lt_width m
  simp only [readBoard, controller, column_div _ _ _ hd, column_mod _ _ _ hd]
  rw [ite_eq_left ⟨trivial, trivial, block_lt ha⟩]
  rcases a with ⟨v, b⟩
  cases b <;> simp [controllerCard, block, Bool.toNat]
  omega

private theorem read_literal {m j : ℕ} {lit : ℕ → Literal} (hj : j < occurrences m) :
    readBoard m lit (literalPos m lit j) = literalCard j := by
  have hd : j < width m := by unfold width depth; omega
  have hn : depth m ≠ 0 := by simp [depth]
  simp [readBoard, literalPos, column_div _ _ _ hd, column_mod _ _ _ hd, hn, hj]

private theorem classify (m : ℕ) (lit : ℕ → Literal) (x : (ℕ × ℕ)) :
    (∃ a, a.1 < occurrences m ∧ x = controller m a ∧ readBoard m lit x = controllerCard m a) ∨
    (∃ j < occurrences m, x = literalPos m lit j ∧ readBoard m lit x = literalCard j) ∨
    readBoard m lit x = fillerCard m x := by
  unfold readBoard
  dsimp only
  split
  · rename_i h
    obtain ⟨hr, hd, hb⟩ := h
    let b := x.2 / width m
    let a : Literal := (b / 2, decide (b % 2 = 1))
    have hm : a.2.toNat = b % 2 := by
      dsimp [a]
      by_cases h : b % 2 = 1 <;> simp [h, Bool.toNat]
      omega
    have hblock : block a = b := by unfold block; rw [hm]; dsimp [a]; omega
    have hc := Nat.div_add_mod x.2 (width m)
    refine Or.inl ⟨a, by dsimp [a, b]; omega, ?_, ?_⟩
    · apply Prod.ext hr
      simp only [controller, hblock, b]
      omega
    · exact Prod.ext rfl hm.symm
  · split
    · rename_i h
      obtain ⟨hr, hd, hb⟩ := h
      refine Or.inr (Or.inl ⟨_, hd, Prod.ext hr ?_, rfl⟩)
      simp only [literalPos, ← hb]
      exact (Nat.div_add_mod x.2 (width m)).symm
    · exact Or.inr (Or.inr rfl)

/-! ### The deck and stock order -/

private def phase (m : ℕ) (c : (ℕ × ℕ)) : ℕ :=
  if c.1 ≤ m then
    if c.2 = 3 then 0 else if c.2 = 0 then 4 else 7
  else if c.1 ≤ m + occurrences m then
    if 2 ≤ c.2 then 0 else if c.2 = 0 then 2 else 5
  else if c.2 = 0 then
    if c.1 ≤ m + occurrences m + side m then 1 else 3
  else if c.2 = 1 then
    if c.1 ≤ m + occurrences m + side m * (depth m + 1) then 6 else 8
  else 9

private def pool (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun r => (List.range 4).map fun s => (r + 1, s)

private theorem mem_pool {n : ℕ} {c : (ℕ × ℕ)} :
    c ∈ pool n ↔ 1 ≤ c.1 ∧ c.1 ≤ n ∧ c.2 < 4 := by
  simp only [pool, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨r, hr, s, hs, rfl⟩
    exact ⟨by simp, by omega, hs⟩
  · rintro ⟨hr, hn, hs⟩
    exact ⟨c.1 - 1, by omega, c.2, hs, Prod.ext (by omega) rfl⟩

private theorem pool_length (n : ℕ) : (pool n).length = 4 * n := by
  simp [pool, List.length_flatMap, Nat.mul_comm]

private theorem pool_nodup (n : ℕ) : (pool n).Nodup := by
  rw [pool, List.nodup_flatMap]
  refine ⟨fun r _ => List.nodup_range.map (fun a b h => congrArg Prod.snd h), ?_⟩
  apply List.nodup_range.pairwise_of_forall_ne
  intro a ha b hb hne c hc hd
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hc
  obtain ⟨t, _, h⟩ := List.mem_map.mp hd
  exact hne (by simpa using congrArg Prod.fst h.symm)

private def InStockOrder (m : ℕ) (a b : (ℕ × ℕ)) : Prop :=
  phase m a < phase m b ∨ phase m a = phase m b ∧ a.1 ≤ b.1

private def stockKeys (m : ℕ) : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun p => (pool (capacity m)).filter fun c => phase m c == p

private theorem mem_stockKeys {m : ℕ} {c : (ℕ × ℕ)} :
    c ∈ stockKeys m ↔ c ∈ pool (capacity m) := by
  simp only [stockKeys, List.mem_flatMap, List.mem_range, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, _, hc, _⟩
    exact hc
  · intro hc
    refine ⟨phase m c, ?_, hc, rfl⟩
    unfold phase
    split_ifs <;> decide

private theorem stockKeys_nodup (m : ℕ) : (stockKeys m).Nodup := by
  rw [stockKeys, List.nodup_flatMap]
  refine ⟨fun p _ => (pool_nodup _).filter _, ?_⟩
  apply List.nodup_range.pairwise_of_forall_ne
  intro a ha b hb hne c hca hcb
  exact hne ((beq_iff_eq.mp (List.mem_filter.mp hca).2).symm.trans
    (beq_iff_eq.mp (List.mem_filter.mp hcb).2))

private theorem stockKeys_order (m : ℕ) :
    (stockKeys m).Pairwise (InStockOrder m) := by
  rw [stockKeys, List.pairwise_flatMap]
  constructor
  · intro p hp
    have h : (pool (capacity m)).Pairwise (fun a b => a.1 ≤ b.1) := by
      rw [pool, List.pairwise_flatMap]
      exact ⟨fun r _ => List.pairwise_map.mpr (List.pairwise_of_forall (by simp)),
        List.pairwise_lt_range.imp (fun h a ha b hb => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
          omega)⟩
    apply (h.filter _).imp_of_mem
    intro a b ha hb hab
    exact Or.inr ⟨(beq_iff_eq.mp (List.mem_filter.mp ha).2).trans
      (beq_iff_eq.mp (List.mem_filter.mp hb).2).symm, hab⟩
  · apply List.pairwise_lt_range.imp
    intro p q hp a ha b hb
    exact Or.inl (by
      simpa only [beq_iff_eq.mp (List.mem_filter.mp ha).2,
        beq_iff_eq.mp (List.mem_filter.mp hb).2] using hp)

private def mirror (m : ℕ) (c : (ℕ × ℕ)) : (ℕ × ℕ) := (2 * capacity m + 1 - c.1, c.2)

private def triangle (L : ℕ) : List (List (ℕ × ℕ)) :=
  (List.range L).map fun j => (List.range (L - j)).map fun p => (j, p)

private def pyramid (m : ℕ) (lit : ℕ → Literal) : List (List (ℕ × ℕ)) :=
  (triangle (side m)).map fun row => row.map (readBoard m lit)

private def layout (m : ℕ) (lit : ℕ → Literal) : PyramidSolitaireInstance :=
  let board := pyramid m lit
  let spare := (pool (capacity m)).filter fun c => !board.flatten.contains c
  (2 * capacity m, board, (stockKeys m).map (mirror m) ++ spare)

private theorem mem_triangle {L : ℕ} {x : (ℕ × ℕ)} :
    x ∈ (triangle L).flatten ↔ x.1 + x.2 < L := by
  simp only [triangle, ← List.flatMap_def, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨j, hj, p, hp, rfl⟩
    omega
  · intro h
    exact ⟨x.1, by omega, x.2, by omega, rfl⟩

private theorem triangle_nodup (L : ℕ) : (triangle L).flatten.Nodup := by
  rw [triangle, ← List.flatMap_def, List.nodup_flatMap]
  refine ⟨fun j _ => List.nodup_range.map (fun a b h => congrArg Prod.snd h), ?_⟩
  apply List.nodup_range.pairwise_of_forall_ne
  intro a ha b hb hne x hx hy
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨t, _, h⟩ := List.mem_map.mp hy
  exact hne (congrArg Prod.fst h.symm)

private theorem board_mem_pool {m : ℕ} {lit : ℕ → Literal} {x : (ℕ × ℕ)}
    (hx : x.1 + x.2 < side m) :
    readBoard m lit x ∈ pool (capacity m) := by
  rw [mem_pool]
  rcases classify m lit x with ⟨a, ha, _, h⟩ | ⟨j, hj, _, h⟩ | h
  · rw [h]
    have hc := Bool.toNat_le (c := a.2)
    simp only [controllerCard, capacity]
    omega
  · rw [h]
    simp only [literalCard, capacity, occurrences] at *
    omega
  · rw [h]
    have hb := squareIndex_lt hx
    simp only [fillerCard, capacity]
    omega

private theorem board_inj {m : ℕ} {lit : ℕ → Literal} {x y : (ℕ × ℕ)}
    (hx : x.1 + x.2 < side m) (hy : y.1 + y.2 < side m)
    (h : readBoard m lit x = readBoard m lit y) : x = y := by
  rcases classify m lit x with ⟨a, ha, rfl, hxa⟩ | ⟨j, hj, rfl, hxa⟩ | hxa <;>
    rcases classify m lit y with ⟨b, hb, rfl, hyb⟩ | ⟨k, hk, rfl, hyb⟩ | hyb <;>
    rw [hxa, hyb] at h <;>
    simp only [controllerCard, literalCard, fillerCard, Prod.mk.injEq] at h
  · have e : a = b := by
      apply block_injective
      unfold block
      omega
    rw [e]
  · unfold occurrences at hk
    omega
  · omega
  · unfold occurrences at hj
    omega
  · have e : j = k := by omega
    rw [e]
  · unfold occurrences at hj
    omega
  · omega
  · unfold occurrences at hk
    omega
  · exact squareIndex_inj (m := m) (by omega) (by omega) (by omega)

private theorem layout_layers (m : ℕ) (lit : ℕ → Literal) :
    layers (layout m lit) = side m := by simp [layers, layout, pyramid, triangle]

private theorem layout_position {m : ℕ} {lit : ℕ → Literal} {x : (ℕ × ℕ)} :
    x ∈ positions (layout m lit) ↔ x.1 + x.2 < side m := by
  rw [mem_positions_iff, layout_layers]

private theorem layout_row {m j : ℕ} {lit : ℕ → Literal} (hj : j < side m) :
    (layout m lit).2.1.getD j [] =
      (List.range (side m - j)).map fun p => readBoard m lit (j, p) := by
  simp [layout, pyramid, triangle, List.getD_eq_getElem?_getD, hj]

private theorem layout_card {m : ℕ} {lit : ℕ → Literal} {x : (ℕ × ℕ)}
    (hx : x ∈ positions (layout m lit)) : card (layout m lit) x = readBoard m lit x := by
  rw [layout_position] at hx
  have hr : x.1 < side m := by omega
  have hc : x.2 < side m - x.1 := by omega
  rw [card, layout_row hr]
  simp [List.getD_eq_getElem?_getD, hc]

private theorem even_layout (m : ℕ) (lit : ℕ → Literal) : (layout m lit).1 % 2 = 0 := by
  simp [layout]

private theorem low_layout {m : ℕ} {lit : ℕ → Literal} (x : (ℕ × ℕ))
    (hx : x ∈ positions (layout m lit)) : 2 * (card (layout m lit) x).1 ≤ (layout m lit).1 := by
  rw [layout_card hx]
  exact Nat.mul_le_mul_left 2 (mem_pool.mp (board_mem_pool (layout_position.mp hx))).2.1

private theorem layout_wellFormed (m : ℕ) (lit : ℕ → Literal) :
    WellFormed (layout m lit) := by
  let low := pool (capacity m)
  let used := (pyramid m lit).flatten
  let high := (stockKeys m).map (mirror m)
  let spare := low.filter fun c => !used.contains c
  have hc : 0 < capacity m := by
    unfold capacity
    have hs : 0 < side m := by unfold side; omega
    have := Nat.mul_pos hs hs
    omega
  have used_eq : used = (triangle (side m)).flatten.map (readBoard m lit) := by
    simp only [used, pyramid, List.map_flatten]
  have used_low : ∀ c ∈ used, c ∈ low := by
    intro c h
    rw [used_eq] at h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact board_mem_pool (mem_triangle.mp hx)
  have used_nodup : used.Nodup := by
    rw [used_eq, List.nodup_map_iff_inj_on (triangle_nodup _)]
    exact fun x hx y hy => board_inj (mem_triangle.mp hx) (mem_triangle.mp hy)
  have high_mem : ∀ c, c ∈ high ↔ capacity m < c.1 ∧ c.1 ≤ 2 * capacity m ∧ c.2 < 4 := by
    intro c
    simp only [high, List.mem_map, mem_stockKeys, mem_pool]
    constructor
    · rintro ⟨a, ⟨ha, hb, hs⟩, rfl⟩
      simp only [mirror]
      omega
    · rintro ⟨ha, hb, hs⟩
      refine ⟨mirror m c, ⟨?_, ?_, hs⟩, Prod.ext ?_ rfl⟩ <;> simp only [mirror] <;> omega
  have high_nodup : high.Nodup := by
    apply (List.nodup_map_iff_inj_on (stockKeys_nodup m)).mpr
    intro a ha b hb h
    have h₁ := (mem_pool.mp (mem_stockKeys.mp ha)).2.1
    have h₂ := (mem_pool.mp (mem_stockKeys.mp hb)).2.1
    simp only [mirror, Prod.mk.injEq] at h
    exact Prod.ext (by omega) h.2
  have hs : ∀ c, c ∈ spare ↔ c ∈ low ∧ c ∉ used := by
    intro c
    simp [spare]
  have hall : ∀ c, c ∈ used ++ (high ++ spare) ↔ c ∈ pool (2 * capacity m) := by
    intro c
    simp only [List.mem_append, high_mem, hs]
    constructor
    · rintro (h | h | h)
      · have := mem_pool.mp (used_low c h)
        exact mem_pool.mpr ⟨this.1, by omega, this.2.2⟩
      · exact mem_pool.mpr ⟨by omega, h.2.1, h.2.2⟩
      · have := mem_pool.mp h.1
        exact mem_pool.mpr ⟨this.1, by omega, this.2.2⟩
    · intro h
      obtain ⟨h₁, h₂, h₃⟩ := mem_pool.mp h
      by_cases hhigh : capacity m < c.1
      · exact Or.inr (Or.inl ⟨hhigh, h₂, h₃⟩)
      · by_cases hused : c ∈ used
        · exact Or.inl hused
        · exact Or.inr (Or.inr ⟨mem_pool.mpr ⟨h₁, by omega, h₃⟩, hused⟩)
  have hnd : (used ++ (high ++ spare)).Nodup := by
    rw [List.nodup_append, List.nodup_append]
    refine ⟨used_nodup, ⟨high_nodup, (pool_nodup _).filter _, ?_⟩, ?_⟩
    · rintro c hc _ hs' rfl
      have h₁ := (high_mem c).mp hc
      have h₂ := mem_pool.mp ((hs c).mp hs').1
      omega
    · rintro c hc _ hd rfl
      rcases List.mem_append.mp hd with hd | hd
      · have h₁ := (high_mem c).mp hd
        have h₂ := mem_pool.mp (used_low _ hc)
        omega
      · exact ((hs c).mp hd).2 hc
  refine ⟨by change 0 < 2 * capacity m; omega, ?_, ?_, hnd, ?_⟩
  · intro j hj
    rw [layout_layers] at hj ⊢
    rw [layout_row hj]
    simp
  · intro c h
    exact mem_pool.mp ((hall c).mp h)
  · exact ((List.perm_ext_iff_of_nodup hnd (pool_nodup _)).mpr hall).length_eq.trans (pool_length _)


private def keyAt (m t : ℕ) : (ℕ × ℕ) := (stockKeys m).getD t (0, 0)

private def keyTime (m : ℕ) (c : (ℕ × ℕ)) : ℕ := (stockKeys m).idxOf c

private theorem keyAt_mem {m t : ℕ} (h : t < (stockKeys m).length) :
    keyAt m t ∈ pool (capacity m) := by
  apply mem_stockKeys.mp
  rw [keyAt, List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

private theorem keyTime_lt {m : ℕ} {c : (ℕ × ℕ)} (h : c ∈ pool (capacity m)) :
    keyTime m c < (stockKeys m).length :=
  List.idxOf_lt_length_of_mem (mem_stockKeys.mpr h)

private theorem keyAt_time {m : ℕ} {c : (ℕ × ℕ)} (h : c ∈ pool (capacity m)) :
    keyAt m (keyTime m c) = c := by
  rw [keyAt, List.getD_eq_getElem _ _ (keyTime_lt h)]
  exact List.getElem_idxOf (keyTime_lt h)

private theorem keyTime_at {m t : ℕ} (h : t < (stockKeys m).length) :
    keyTime m (keyAt m t) = t := by
  rw [keyAt, List.getD_eq_getElem _ _ h]
  exact (stockKeys_nodup m).idxOf_getElem t h

private theorem keyAt_order {m t u : ℕ} (hu : u < (stockKeys m).length) (h : t < u) :
    InStockOrder m (keyAt m t) (keyAt m u) := by
  rw [keyAt, keyAt, List.getD_eq_getElem _ _ (h.trans hu), List.getD_eq_getElem _ _ hu]
  exact List.pairwise_iff_getElem.mp (stockKeys_order m) t u (h.trans hu) hu h

private theorem keyTime_order {m : ℕ} {a b : (ℕ × ℕ)}
    (ha : a ∈ pool (capacity m)) (hb : b ∈ pool (capacity m))
    (h : phase m a < phase m b ∨ phase m a = phase m b ∧ a.1 < b.1) :
    keyTime m a < keyTime m b := by
  rcases lt_trichotomy (keyTime m a) (keyTime m b) with ht | ht | ht
  · exact ht
  · have e : a = b := (keyAt_time ha).symm.trans (ht ▸ keyAt_time hb)
    subst b
    rcases h with h | h <;> omega
  · have ho := keyAt_order (keyTime_lt ha) ht
    rw [keyAt_time ha, keyAt_time hb] at ho
    rcases ho with ho | ho <;> rcases h with h | h <;> omega

private theorem stock_early {m t : ℕ} {lit : ℕ → Literal}
    (h : t < (stockKeys m).length) :
    stockCard (layout m lit) t = mirror m (keyAt m t) := by
  have h' : t < ((stockKeys m).map (mirror m)).length := by simpa using h
  simp [stockCard, layout, keyAt, List.getD_eq_getElem?_getD, List.getElem?_append_left h', h]

private theorem stock_late {m t : ℕ} {lit : ℕ → Literal}
    (h : (stockKeys m).length ≤ t) : (stockCard (layout m lit) t).1 ≤ capacity m := by
  let spare := (pool (capacity m)).filter fun c => !(pyramid m lit).flatten.contains c
  let high := (stockKeys m).map (mirror m)
  have ht : high.length ≤ t := by simpa [high] using h
  change ((high ++ spare).getD t (0, 0)).1 ≤ capacity m
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right ht]
  cases he : spare[t - high.length]? with
  | none => exact Nat.zero_le _
  | some c =>
    have hc : c ∈ spare := List.mem_of_getElem? he
    exact (mem_pool.mp (List.mem_filter.mp hc).1).2.1

private theorem timed_key {m : ℕ} {lit : ℕ → Literal} {f : (ℕ × ℕ) → ℕ}
    (hf : Timed (layout m lit) ∅ (stockSize (layout m lit)) f)
    {x : (ℕ × ℕ)} (hx : x ∈ positions (layout m lit)) :
    f x < (stockKeys m).length ∧ (keyAt m (f x)).1 = (readBoard m lit x).1 := by
  have hb := (mem_pool.mp (board_mem_pool (layout_position.mp hx) (lit := lit))).2.1
  have hm := hf.mate x hx (by simp)
  rw [Matches, ite_eq_left (even_layout m lit), layout_card hx] at hm
  change (readBoard m lit x).1 + (stockCard (layout m lit) (f x)).1 = 2 * capacity m + 1 at hm
  have ht : f x < (stockKeys m).length := by
    by_contra! h
    have := stock_late (lit := lit) h
    omega
  rw [stock_early ht] at hm
  have hb' := (mem_pool.mp (keyAt_mem ht)).2.1
  unfold mirror at hm
  exact ⟨ht, by omega⟩

private theorem top_is_filler {m : ℕ} {lit : ℕ → Literal} {x : (ℕ × ℕ)} (hx : x.1 = 0) :
    readBoard m lit x = fillerCard m x := by
  simp [readBoard, hx]

private theorem controller_phase {m : ℕ} {v : ℕ} {s : ℕ} (hv : v < occurrences m) :
    phase m (m + v + 1, s) = (if 2 ≤ s then 0 else if s = 0 then 2 else 5) := by
  simp [phase, show ¬ m + v + 1 ≤ m by omega, show m + v + 1 ≤ m + occurrences m by omega]

private theorem literal_phase {m v s : ℕ} (hv : v < m) :
    phase m (v + 1, s) = (if s = 3 then 0 else if s = 0 then 4 else 7) := by
  simp [phase, show v + 1 ≤ m by omega]

private theorem filler_phase {m : ℕ} {x : (ℕ × ℕ)} {s : ℕ}
    (hx : x.1 + x.2 < side m) :
    phase m ((fillerCard m x).1, s) =
      (if s = 0 then if x.1 = 0 then 1 else 3
        else if s = 1 then if x.1 < depth m + 1 then 6 else 8 else 9) := by
  have he : ∀ r, squareIndex m x + 1 ≤ side m * r ↔ x.1 < r := by
    intro r
    constructor
    · intro h
      by_contra! hn
      have hm := Nat.mul_le_mul_left (side m) hn
      unfold squareIndex at h
      omega
    · intro h
      have hm := Nat.mul_le_mul_left (side m) (show x.1 + 1 ≤ r by omega)
      simp only [Nat.mul_add, Nat.mul_one] at hm
      unfold squareIndex
      omega
  have h₁ := he 1
  have h₂ := he (depth m + 1)
  simp only [Nat.mul_one, Nat.lt_one_iff] at h₁
  simp only [phase, fillerCard, show
    ¬ m + occurrences m + squareIndex m x + 1 ≤ m by omega, show
    ¬ m + occurrences m + squareIndex m x + 1 ≤ m + occurrences m by omega, ite_false]
  simp only [show m + occurrences m + squareIndex m x + 1 ≤ m + occurrences m + side m ↔ x.1 = 0 by
    omega, show m + occurrences m + squareIndex m x + 1 ≤
      m + occurrences m + side m * (depth m + 1) ↔ x.1 < depth m + 1 by omega]

private theorem winning_assignment {m : ℕ} {lit : ℕ → Literal}
    (hv : ∀ j < occurrences m, (lit j).1 < occurrences m)
    (h : PyramidSolitaireFeasible (layout m lit)) :
    ∃ a : ℕ → Bool, ∀ c < m, ∃ s < 3, a (lit (3 * c + s)).1 = (lit (3 * c + s)).2 := by
  obtain ⟨_, f, hf⟩ := play_to_times (even_layout m lit) low_layout h
  let p (x : (ℕ × ℕ)) := phase m (keyAt m (f x))
  have monotone {x y : (ℕ × ℕ)} (hx : x ∈ positions (layout m lit))
      (hy : y ∈ positions (layout m lit)) (hlt : f y < f x) : p y ≤ p x := by
    rcases keyAt_order (timed_key hf hx).1 hlt with hlt | ⟨he, _⟩
    · exact hlt.le
    · exact he.le
  have ctrl_mem {a : Literal} (ha : a.1 < occurrences m) :
      controller m a ∈ positions (layout m lit) := layout_position.mpr (controller_inside ha)
  have lit_mem {j : ℕ} (hj : j < occurrences m) :
      literalPos m lit j ∈ positions (layout m lit) :=
    layout_position.mpr (literal_inside hj (hv j hj))
  have ctrl_rank {a : Literal} (ha : a.1 < occurrences m) :
      (keyAt m (f (controller m a))).1 = m + a.1 + 1 := by
    rw [(timed_key hf (ctrl_mem ha)).2, read_controller ha]
    rfl
  have ctrl_phase {a : Literal} (ha : a.1 < occurrences m) :
      p (controller m a) = 2 ∨ p (controller m a) = 5 := by
    let x := controller m a
    let y : (ℕ × ℕ) := (0, x.2)
    have hy : Covers y x := ⟨rfl, Or.inl rfl⟩
    have hy' := covers_mem (ctrl_mem ha) hy
    have hle := monotone (ctrl_mem ha) hy' ((hf.before x (ctrl_mem ha) (by simp) y hy).2)
    have hkey := (timed_key hf hy').2.trans (congrArg Prod.fst (top_is_filler (x := y) rfl))
    have he : p y = phase m ((fillerCard m y).1, (keyAt m (f y)).2) :=
      congrArg (phase m) (Prod.ext hkey rfl)
    rw [filler_phase (layout_position.mp hy')] at he
    have hpos : 0 < p y := by split_ifs at he <;> omega
    have he' : p x = phase m (m + a.1 + 1, (keyAt m (f x)).2) :=
      congrArg (phase m) (Prod.ext (ctrl_rank ha) rfl)
    rw [controller_phase ha] at he'
    change p y ≤ p x at hle
    change p x = 2 ∨ p x = 5
    split_ifs at he' <;> omega
  have lit_rank {j : ℕ} (hj : j < occurrences m) :
      (keyAt m (f (literalPos m lit j))).1 = j / 3 + 1 := by
    rw [(timed_key hf (lit_mem hj)).2, read_literal hj]
    rfl
  have early_lit {j : ℕ} (hj : j < occurrences m) :
      (p (literalPos m lit j) = 4 ∧ p (controller m (lit j)) = 2) ∨
        (p (literalPos m lit j) = 7 ∧
          ((keyAt m (f (literalPos m lit j))).2 = 1 ∨
            (keyAt m (f (literalPos m lit j))).2 = 2)) := by
    let x := literalPos m lit j
    let y := controller m (lit j)
    have hy := ctrl_mem (hv j hj)
    have hbefore := ancestor_before hf (lit_mem hj) (controller_over_literal hj)
      (by simp [x, y, controller, literalPos, depth] : y.1 < x.1)
    have hle := monotone (lit_mem hj) hy hbefore
    have hyp := ctrl_phase (hv j hj)
    have hs := (mem_pool.mp (keyAt_mem (timed_key hf (lit_mem hj)).1)).2.2
    have he : p x = phase m (j / 3 + 1, (keyAt m (f x)).2) :=
      congrArg (phase m) (Prod.ext (lit_rank hj) rfl)
    rw [literal_phase (by unfold occurrences at hj; omega)] at he
    change p y ≤ p x at hle
    change p y = 2 ∨ p y = 5 at hyp
    change (keyAt m (f x)).2 < 4 at hs
    change (p x = 4 ∧ p y = 2) ∨
      (p x = 7 ∧ ((keyAt m (f x)).2 = 1 ∨ (keyAt m (f x)).2 = 2))
    split_ifs at he <;> omega
  let a (v : ℕ) : Bool := decide (p (controller m (v, true)) = 2)
  have chosen {v : ℕ} {b : Bool} (hv' : v < occurrences m)
      (hb : p (controller m (v, b)) = 2) : a v = b := by
    cases b with
    | true => simp [a, hb]
    | false =>
      simp only [a, decide_eq_false_iff_not]
      intro ht
      let x := controller m (v, true)
      let y := controller m (v, false)
      have hx : x ∈ positions (layout m lit) := ctrl_mem hv'
      have hy : y ∈ positions (layout m lit) := ctrl_mem hv'
      have key_zero (b : Bool) (hh : p (controller m (v, b)) = 2) :
          keyAt m (f (controller m (v, b))) = (m + v + 1, 0) := by
        have hr := ctrl_rank (a := (v, b)) hv'
        have he : p (controller m (v, b)) =
            phase m (m + v + 1, (keyAt m (f (controller m (v, b)))).2) :=
          congrArg (phase m) (Prod.ext hr rfl)
        rw [controller_phase hv'] at he
        refine Prod.ext hr ?_
        split_ifs at he <;> omega
      have ht' : f x = f y := by
        rw [← keyTime_at (timed_key hf hx).1, ← keyTime_at (timed_key hf hy).1,
          key_zero true ht, key_zero false hb]
      have e := hf.injective x hx (by simp) y hy (by simp) ht'
      have eb := congrArg (fun z : (ℕ × ℕ) => z.2 / width m) e
      simp only [x, y, controller, column_div _ _ _ (depth_lt_width m)] at eb
      exact Bool.noConfusion (congrArg Prod.snd (block_injective eb))
  refine ⟨a, fun c hc => ?_⟩
  have hidx (s : ℕ) (hs : s < 3) : 3 * c + s < occurrences m := by
    unfold occurrences
    omega
  by_contra! hbad
  have hlate (s : ℕ) (hs : s < 3) : (keyAt m (f (literalPos m lit (3 * c + s)))).2 = 1 ∨
      (keyAt m (f (literalPos m lit (3 * c + s)))).2 = 2 := by
    have hj := hidx s hs
    rcases early_lit hj with h | h
    · exact (hbad s hs (chosen (hv _ hj) h.2)).elim
    · exact h.2
  have hne (s t : ℕ) (hs : s < 3) (ht : t < 3) (hst : s ≠ t) :
      (keyAt m (f (literalPos m lit (3 * c + s)))).2 ≠
        (keyAt m (f (literalPos m lit (3 * c + t)))).2 := by
    intro he
    let x := literalPos m lit (3 * c + s)
    let y := literalPos m lit (3 * c + t)
    have hx : x ∈ positions (layout m lit) := lit_mem (hidx s hs)
    have hy : y ∈ positions (layout m lit) := lit_mem (hidx t ht)
    have rk₁ := lit_rank (hidx s hs)
    have rk₂ := lit_rank (hidx t ht)
    have ek : keyAt m (f x) = keyAt m (f y) := Prod.ext (by
      rw [rk₁, rk₂]
      omega) he
    have et : f x = f y := by
      rw [← keyTime_at (timed_key hf hx).1, ← keyTime_at (timed_key hf hy).1, ek]
    have e := hf.injective x hx (by simp) y hy (by simp) et
    have er := congrArg (fun z : (ℕ × ℕ) => z.2 % width m) e
    have hs' : 3 * c + s < width m := by have := hidx s hs; unfold width depth; omega
    have ht' : 3 * c + t < width m := by have := hidx t ht; unfold width depth; omega
    simp only [x, y, literalPos, column_mod _ _ _ hs', column_mod _ _ _ ht'] at er
    omega
  have := hlate 0 (by decide)
  have := hlate 1 (by decide)
  have := hlate 2 (by decide)
  have := hne 0 1 (by decide) (by decide) (by decide)
  have := hne 0 2 (by decide) (by decide) (by decide)
  have := hne 1 2 (by decide) (by decide) (by decide)
  omega


private def swapSuit (s t : ℕ) : ℕ := if t = s then 0 else if t = 0 then s else t

private theorem swapSuit_involutive (s : ℕ) : Function.Involutive (swapSuit s) := by
  intro t
  unfold swapSuit
  split_ifs <;> omega

private theorem swapSuit_lt {s t : ℕ} (hs : s < 3) (ht : t < 3) : swapSuit s t < 3 := by
  unfold swapSuit
  split_ifs <;> omega

private theorem swapSuit_eq_zero (s t : ℕ) : swapSuit s t = 0 ↔ t = s := by
  unfold swapSuit
  split_ifs <;> omega

private def Ready (m : ℕ) (a : ℕ → Bool) (x : (ℕ × ℕ)) : Prop :=
  ∀ b : Literal, Above (controller m b) x → a b.1 = b.2

private theorem ready_above {m : ℕ} {a : ℕ → Bool} {x y : (ℕ × ℕ)}
    (h : Ready m a x) (hy : Above y x) : Ready m a y :=
  fun b hb => h b (above_trans hb hy)

private theorem ready_literal {m j : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    (hj : j < occurrences m) (ha : a (lit j).1 = (lit j).2) :
    Ready m a (literalPos m lit j) := by
  intro b hb
  rwa [unique_controller_over_literal hj hb]

open Classical in
private noncomputable def appointment (m : ℕ) (lit : ℕ → Literal) (a : ℕ → Bool)
    (choice : ℕ → ℕ) (x : (ℕ × ℕ)) : (ℕ × ℕ) :=
  let q := readBoard m lit x
  (q.1, if q.1 ≤ m then swapSuit (choice (q.1 - 1)) q.2
    else if q.1 ≤ m + occurrences m then
      if a (q.1 - (m + 1)) = decide (q.2 = 1) then 0 else 1
    else if x.1 < depth m + 1 ∧ Ready m a x then 0 else 1)

private theorem appointment_first (m : ℕ) (lit : ℕ → Literal) (a : ℕ → Bool)
    (choice : ℕ → ℕ) (x : (ℕ × ℕ)) :
    (appointment m lit a choice x).1 = (readBoard m lit x).1 := rfl

private theorem appointment_ctrl {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool} {choice : ℕ → ℕ}
    {x : (ℕ × ℕ)} {b : Literal} (hv : b.1 < occurrences m)
    (h : readBoard m lit x = controllerCard m b) :
    appointment m lit a choice x = (m + b.1 + 1, if a b.1 = b.2 then 0 else 1) := by
  have h₁ : ¬ m + b.1 + 1 ≤ m := by omega
  have h₂ : m + b.1 + 1 ≤ m + occurrences m := by omega
  have h₃ : m + b.1 + 1 - (m + 1) = b.1 := by omega
  have h₄ : decide (b.2.toNat = 1) = b.2 := by cases b.2 <;> rfl
  simp only [appointment, h, controllerCard, h₁, h₂, ite_false, ite_true, h₃, h₄]

private theorem appointment_lit {m j : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool} {choice : ℕ → ℕ}
    {x : (ℕ × ℕ)} (hj : j < occurrences m) (h : readBoard m lit x = literalCard j) :
    appointment m lit a choice x = (j / 3 + 1, swapSuit (choice (j / 3)) (j % 3)) := by
  have h₁ : j / 3 + 1 ≤ m := by unfold occurrences at hj; omega
  simp [appointment, h, literalCard, h₁]

open Classical in
private theorem appointment_filler {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} {x : (ℕ × ℕ)} (h : readBoard m lit x = fillerCard m x) :
    appointment m lit a choice x =
      ((fillerCard m x).1, if x.1 < depth m + 1 ∧ Ready m a x then 0 else 1) := by
  simp only [appointment, h, fillerCard, show
    ¬ m + occurrences m + squareIndex m x + 1 ≤ m by omega, show
    ¬ m + occurrences m + squareIndex m x + 1 ≤ m + occurrences m by omega, ite_false]

private theorem appointment_mem {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} (hchoice : ∀ c < m, choice c < 3) {x : (ℕ × ℕ)}
    (hx : x.1 + x.2 < side m) : appointment m lit a choice x ∈ pool (capacity m) := by
  obtain ⟨hr, hc, _⟩ := mem_pool.mp (board_mem_pool (lit := lit) hx)
  apply mem_pool.mpr
  refine ⟨hr, hc, ?_⟩
  rcases classify m lit x with ⟨b, hb, _, eq⟩ | ⟨j, hj, _, eq⟩ | eq
  · rw [appointment_ctrl hb eq]
    split <;> simp
  · rw [appointment_lit hj eq]
    have hs := hchoice (j / 3) (by unfold occurrences at hj; omega)
    exact (swapSuit_lt hs (show j % 3 < 3 by omega)).trans (by decide)
  · rw [appointment_filler eq]
    split <;> simp

private theorem appointment_inj {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} {x y : (ℕ × ℕ)} (hx : x.1 + x.2 < side m)
    (hy : y.1 + y.2 < side m) (h : appointment m lit a choice x = appointment m lit a choice y) :
    x = y := by
  apply board_inj (lit := lit) hx hy
  have hr := congrArg Prod.fst h
  rw [appointment_first, appointment_first] at hr
  refine Prod.ext hr ?_
  rcases classify m lit x with ⟨b, hb, _, eqx⟩ | ⟨j, hj, _, eqx⟩ | eqx <;>
    rcases classify m lit y with ⟨c, hc, _, eqy⟩ | ⟨k, hk, _, eqy⟩ | eqy <;>
    rw [eqx, eqy] at hr ⊢ <;>
    simp only [controllerCard, literalCard, fillerCard] at hr ⊢
  · have e : b.1 = c.1 := by omega
    rw [appointment_ctrl hb eqx, appointment_ctrl hc eqy, ← e] at h
    have he : b.2 = c.2 := by
      have hh := (Prod.mk.inj h).2
      generalize a b.1 = u, b.2 = v, c.2 = w at hh ⊢
      cases u <;> cases v <;> cases w <;> simp at hh ⊢
    rw [he]
  · unfold occurrences at hk
    omega
  · omega
  · unfold occurrences at hj
    omega
  · have e : j / 3 = k / 3 := by omega
    rw [appointment_lit hj eqx, appointment_lit hk eqy, ← e] at h
    exact (swapSuit_involutive _).injective (congrArg Prod.snd h)
  · unfold occurrences at hj
    omega
  · omega
  · unfold occurrences at hk
    omega

private theorem appointment_ctrl_phase {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} {x : (ℕ × ℕ)} {b : Literal} (hv : b.1 < occurrences m)
    (h : readBoard m lit x = controllerCard m b) :
    phase m (appointment m lit a choice x) = if a b.1 = b.2 then 2 else 5 := by
  rw [appointment_ctrl hv h, controller_phase hv]
  split <;> decide

private theorem appointment_lit_phase {m j : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} {x : (ℕ × ℕ)} (hj : j < occurrences m)
    (hs : choice (j / 3) < 3) (h : readBoard m lit x = literalCard j) :
    phase m (appointment m lit a choice x) = if j % 3 = choice (j / 3) then 4 else 7 := by
  rw [appointment_lit hj h, literal_phase (by unfold occurrences at hj; omega)]
  have hb := swapSuit_lt hs (show j % 3 < 3 by omega)
  rw [ite_eq_right (by omega), if_congr (swapSuit_eq_zero _ _) rfl rfl]

open Classical in
private theorem appointment_filler_phase {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} {x : (ℕ × ℕ)} (hx : x.1 + x.2 < side m)
    (h : readBoard m lit x = fillerCard m x) :
    phase m (appointment m lit a choice x) =
      if x.1 = 0 then 1 else if x.1 < depth m + 1 then
        if Ready m a x then 3 else 6
      else 8 := by
  rw [appointment_filler h, filler_phase hx]
  by_cases hz : x.1 = 0
  · have hr : Ready m a x := fun b hb => by
      have := hb.1
      simp [controller, hz] at this
    simp [hz, hr]
  · by_cases hlt : x.1 < depth m + 1 <;> by_cases hr : Ready m a x <;> simp [hz, hlt, hr]

set_option maxHeartbeats 1000000 in
-- Compare phases in each of the nine pairs of card classes.
private theorem appointment_order {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    {choice : ℕ → ℕ} (hs : ∀ c < m, choice c < 3)
    (hchoice : ∀ c < m, a (lit (3 * c + choice c)).1 = (lit (3 * c + choice c)).2)
    {x y : (ℕ × ℕ)} (hx : x.1 + x.2 < side m) (hy : y.1 + y.2 < side m)
    (hc : Covers y x) :
    phase m (appointment m lit a choice y) < phase m (appointment m lit a choice x) ∨
      phase m (appointment m lit a choice y) = phase m (appointment m lit a choice x) ∧
        (appointment m lit a choice y).1 < (appointment m lit a choice x).1 := by
  have hr := hc.1
  have ha := covers_above hc
  have getChoice {j : ℕ} (hj : j < occurrences m) : choice (j / 3) < 3 :=
    hs _ (by unfold occurrences at hj; omega)
  have litReady {j : ℕ} (hj : j < occurrences m) (he : j % 3 = choice (j / 3)) :
      Ready m a (literalPos m lit j) := by
    apply ready_literal hj
    have hh := hchoice (j / 3) (by unfold occurrences at hj; omega)
    rwa [show 3 * (j / 3) + choice (j / 3) = j by omega] at hh
  rcases classify m lit x with ⟨b, hb, ex, eqx⟩ | ⟨j, hj, ex, eqx⟩ | eqx <;>
    rcases classify m lit y with ⟨c, hc', ey, eqy⟩ | ⟨k, hk, ey, eqy⟩ | eqy
  · simp [ex, ey, controller] at hr
  · simp [ex, ey, controller, literalPos, depth] at hr
  · rw [appointment_ctrl_phase hb eqx, appointment_filler_phase hy eqy]
    have ey : y.1 = 0 := by simp only [ex, controller] at hr; omega
    left
    simp only [ey, ite_true]
    split <;> decide
  · have hd : 1 < depth m := by unfold depth; omega
    simp only [ex, ey, controller, literalPos] at hr
    omega
  · simp [ex, ey, literalPos] at hr
  · rw [appointment_lit_phase hj (getChoice hj) eqx, appointment_filler_phase hy eqy]
    have hylt : y.1 < depth m + 1 := by simp only [ex, literalPos] at hr; omega
    by_cases he : j % 3 = choice (j / 3)
    · have hR : Ready m a y := ready_above (ex ▸ litReady hj he) ha
      left
      simp only [he, hylt, hR, ite_true]
      split <;> decide
    · left
      simp only [he, hylt, ite_false, ite_true]
      split_ifs <;> decide
  · rw [appointment_filler_phase hx eqx, appointment_ctrl_phase hc' eqy]
    have hx₀ : x.1 ≠ 0 := by omega
    have hR (h : Ready m a x) : a c.1 = c.2 := h c (ey ▸ ha)
    left
    by_cases h : Ready m a x
    · simp only [hx₀, hR h, h, ite_false, ite_true]
      split_ifs <;> decide
    · simp only [hx₀, h, ite_false]
      split_ifs <;> decide
  · rw [appointment_filler_phase hx eqx, appointment_lit_phase hk (getChoice hk) eqy]
    have hx₀ : x.1 ≠ 0 := by omega
    have hlarge : ¬ x.1 < depth m + 1 := by simp only [ey, literalPos] at hr; omega
    left
    simp only [hx₀, hlarge, ite_false]
    split <;> decide
  · rw [appointment_filler_phase hx eqx, appointment_filler_phase hy eqy,
      appointment_first, appointment_first, eqx, eqy]
    have hlt : (fillerCard m y).1 < (fillerCard m x).1 := by
      have := squareIndex_order (m := m) (y := y) (x := x) (by omega) (by omega)
      simp only [fillerCard]
      omega
    have hR (h : Ready m a x) : Ready m a y := ready_above h ha
    simp only [show x.1 ≠ 0 by omega, ite_false]
    split_ifs <;> first | omega | exact (by exfalso; solve_by_elim)

private theorem feasible_of_assignment {m : ℕ} {lit : ℕ → Literal} {a : ℕ → Bool}
    (ha : ∀ c < m, ∃ s < 3, a (lit (3 * c + s)).1 = (lit (3 * c + s)).2) :
    PyramidSolitaireFeasible (layout m lit) := by
  classical
  let choice (c : ℕ) := if hc : c < m then (ha c hc).choose else 0
  have hchoice (c : ℕ) (hc : c < m) :
      choice c < 3 ∧ a (lit (3 * c + choice c)).1 = (lit (3 * c + choice c)).2 := by
    simpa only [choice, dite_eq_left hc] using (ha c hc).choose_spec
  let k := appointment m lit a choice
  have kmem {x : (ℕ × ℕ)} (hx : x ∈ positions (layout m lit)) : k x ∈ pool (capacity m) :=
    appointment_mem (fun c hc => (hchoice c hc).1) (layout_position.mp hx)
  apply times_to_play (f := fun x => keyTime m (k x))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx _
    have ht := keyTime_lt (kmem hx)
    simp only [stockSize, layout, List.length_append, List.length_map]
    omega
  · intro x hx _
    rw [stock_early (keyTime_lt (kmem hx)), keyAt_time (kmem hx), layout_card hx,
      Matches, ite_eq_left (even_layout m lit)]
    have hb := (mem_pool.mp (kmem hx)).2.1
    change (readBoard m lit x).1 + (2 * capacity m + 1 - (k x).1) = 2 * capacity m + 1
    have he : (k x).1 = (readBoard m lit x).1 := rfl
    omega
  · intro x hx _ y hy _ he
    have hxy : k x = k y := (keyAt_time (kmem hx)).symm.trans (he ▸ keyAt_time (kmem hy))
    exact appointment_inj (layout_position.mp hx) (layout_position.mp hy) hxy
  · intro x hx _ y hc
    have hy := covers_mem hx hc
    exact ⟨by simp, keyTime_order (kmem hy) (kmem hx)
      (appointment_order (fun c h => (hchoice c h).1) (fun c h => (hchoice c h).2)
        (layout_position.mp hx) (layout_position.mp hy) hc)⟩


/-! ### Translation from the encoded SAT instance -/

open Cslib.Logic.LegacyPL
open MetaMathlibExt.BitstringEncoding

private abbrev SatInstance := MonotoneThreeSat.MonotoneThreeSatInstance

private def names (φ : CNF) : List ℕ := φ.flatten.map Prod.fst

private def matchingIndices (xs : List ℕ) (v : ℕ) : List ℕ :=
  xs.zipIdx.flatMap fun (w, j) => if w = v then [j] else []

private def representative (xs : List ℕ) (v : ℕ) : ℕ := (matchingIndices xs v).headD 0

private theorem name_at_representative {xs : List ℕ} {v : ℕ} (hv : v ∈ xs) :
    xs[representative xs v]? = some v := by
  have hmem : ∀ j, j ∈ matchingIndices xs v ↔ xs[j]? = some v := by
    intro j
    simp only [matchingIndices, List.mem_flatMap]
    constructor
    · rintro ⟨⟨w, k⟩, hk, h⟩
      dsimp only at h
      split at h
      · simp only [List.mem_singleton] at h
        subst w
        subst k
        exact List.mk_mem_zipIdx_iff_getElem?.mp hk
      · simp at h
    · intro h
      exact ⟨(v, j), List.mk_mem_zipIdx_iff_getElem?.mpr h, by simp⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hv
  have hj' := (hmem j).mpr hj
  unfold representative
  cases he : matchingIndices xs v with
  | nil => simp [he] at hj'
  | cons k ks => exact (hmem k).mp (by simp [he])

private def sourceLiteral (φ : CNF) (j : ℕ) : Literal :=
  (φ.getD (j / 3) []).getD (j % 3) (0, false)

private def compactLiteral (φ : CNF) (j : ℕ) : Literal :=
  let l := sourceLiteral φ j
  (representative (names φ) l.1, l.2)

private theorem names_length {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) :
    (names φ).length = occurrences φ.length := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs := ih (fun d hd => h d (by simp [hd]))
    simp [names, List.flatten_cons, occurrences] at hcs ⊢
    omega

private theorem sourceLiteral_idx {φ : CNF} {c s : ℕ} (hc : c < φ.length)
    (hs : s < φ[c].length) (h3 : s < 3) :
    sourceLiteral φ (3 * c + s) = φ[c][s] := by
  have he : (3 * c + s) / 3 = c := by omega
  have hf : (3 * c + s) % 3 = s := by omega
  simp only [sourceLiteral, he, hf, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hs]

private theorem sourceLiteral_mem {φ : CNF} (h : ∀ c ∈ φ, c.length = 3)
    {j : ℕ} (hj : j < occurrences φ.length) :
    sourceLiteral φ j ∈ φ.flatten := by
  have hc : j / 3 < φ.length := by unfold occurrences at hj; omega
  have hs : j % 3 < φ[j / 3].length := by rw [h _ (List.getElem_mem hc)]; omega
  have h₁ : sourceLiteral φ j = φ[j / 3][j % 3] := by
    simp only [sourceLiteral, List.getD_eq_getElem _ _ hc, List.getD_eq_getElem _ _ hs]
  rw [h₁]
  exact List.mem_flatten.mpr ⟨_, List.getElem_mem hc, List.getElem_mem hs⟩

private theorem sourceName_mem {φ : CNF} {l : Literal} (h : l ∈ φ.flatten) : l.1 ∈ names φ :=
  List.mem_map.mpr ⟨l, h, rfl⟩

private theorem sat_layout {φ : CNF} (h : ∀ c ∈ φ, c.length = 3) :
    PyramidSolitaireFeasible (layout φ.length (compactLiteral φ)) ↔ CNFSat φ := by
  constructor
  · intro hp
    obtain ⟨a, ha⟩ := winning_assignment
      (m := φ.length) (lit := compactLiteral φ) (fun j hj => by
        have hr := name_at_representative (sourceName_mem (sourceLiteral_mem h hj))
        have hb := (List.getElem?_eq_some_iff.mp hr).1
        rw [names_length h] at hb
        exact hb) hp
    refine ⟨fun v => a (representative (names φ) v), ?_⟩
    intro c hc
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨s, hs, he⟩ := ha j hj
    have hs' : s < φ[j].length := by rw [h _ (List.getElem_mem hj)]; exact hs
    rw [compactLiteral, sourceLiteral_idx hj hs' hs] at he
    exact ⟨(φ[j][s]).1, (φ[j][s]).2, List.getElem_mem hs', he⟩
  · rintro ⟨a, ha⟩
    apply feasible_of_assignment (a := fun j => a ((names φ).getD j 0))
    intro j hj
    obtain ⟨v, b, hmem, he⟩ := ha φ[j] (List.getElem_mem hj)
    obtain ⟨s, hs, hs'⟩ := List.mem_iff_getElem.mp hmem
    have hs₃ : s < 3 := by simpa only [h _ (List.getElem_mem hj)] using hs
    have hv := sourceName_mem (l := (v, b)) (List.mem_flatten.mpr ⟨_, List.getElem_mem hj, hmem⟩)
    refine ⟨s, hs₃, ?_⟩
    simp only [compactLiteral, sourceLiteral_idx hj hs hs₃, hs', List.getD_eq_getElem?_getD,
      name_at_representative hv, Option.getD_some, he]

private def validInput (i : SatInstance) : Bool :=
  i.2.all fun c => (c.length == 3) && (c.all fun l => decide (l.1 < i.1)) &&
    ((c.all Prod.snd) || (c.all fun l => !l.2))

private theorem validInput_iff (i : SatInstance) :
    validInput i = true ↔ MonotoneThreeSat.WellFormed i := by
  simp [validInput, MonotoneThreeSat.WellFormed, List.all_eq_true, and_assoc]

private abbrev rejected : PyramidSolitaireInstance := (0, [], [])

private def translate (i : SatInstance) : PyramidSolitaireInstance :=
  if validInput i then layout i.2.length (compactLiteral i.2) else rejected

private def reduce (bits : List Bool) : List Bool :=
  bitEncode ((bitDecode (α := SatInstance) bits).elim rejected translate)

private theorem reduce_correct (bits : List Bool) :
    MonotoneThreeSat.monotoneThreeSatDec bits = pyramidSolitaireDec (reduce bits) := by
  classical
  cases h : bitDecode (α := SatInstance) bits with
  | none => simp [MonotoneThreeSat.monotoneThreeSatDec, reduce, h, pyramidSolitaireDec, WellFormed]
  | some i =>
    by_cases hw : MonotoneThreeSat.WellFormed i
    · have hb := (validInput_iff i).mpr hw
      simp only [MonotoneThreeSat.monotoneThreeSatDec, reduce, h, Option.elim_some, translate,
        hb, ite_true, pyramidSolitaireDec, bitDecode_bitEncode,
        layout_wellFormed, true_and, hw]
      congr 1
      rw [sat_layout (fun c hc => (hw c hc).1), cnfSat_iff_exists_satisfies]
      apply propext
      constructor
      · rintro ⟨v, _, hv⟩
        exact ⟨_, hv⟩
      · rintro ⟨a, ha⟩
        refine ⟨List.ofFn (fun j : Fin i.1 => a j), by simp, ?_⟩
        intro c hc
        obtain ⟨l, hl, he⟩ := ha c hc
        have hlt := (hw c hc).2.1 l hl
        exact ⟨l, hl, by simpa [List.getD_eq_getElem?_getD, hlt, CNFLiteral.Satisfies] using he⟩
    · have hb : validInput i = false := Bool.eq_false_iff.mpr (mt (validInput_iff i).mp hw)
      simp [MonotoneThreeSat.monotoneThreeSatDec, reduce, h, translate, hb, hw,
        pyramidSolitaireDec, WellFormed]


/-! ### Polynomial running time -/

open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.BinaryNatArith
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

section
variable {α β : Type} [BitstringEncoding α]

private theorem rawBin {γ : Type} [BitstringEncoding γ] {op : ℕ × ℕ → γ}
    (hop : PolyRaw op) {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => op (f a, g a)) :=
  (hf.pair hg).comp hop

private theorem rawEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => decide (f a = g a)) :=
  (hf.pair hg).comp PolyRaw.natEq

private theorem rawAnd {p q : α → Prop} [∀ x, Decidable (p x)] [∀ x, Decidable (q x)]
    (hp : PolyRaw (fun a => decide (p a))) (hq : PolyRaw (fun a => decide (q a))) :
    PolyRaw (fun a => decide (p a ∧ q a)) :=
  (PolyRaw.boolOp (· && ·) hp hq).congr fun _ => by simp

variable [BitstringEncoding β]

private theorem rawIf {p : α → Prop} [∀ x, Decidable (p x)] {f g : α → β}
    (hp : PolyRaw (fun a => decide (p a))) (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw (fun a => if p a then f a else g a) :=
  (PolyRaw.ite hp hf hg).congr fun _ => by simp

private theorem rawHead (d : β) : PolyRaw (fun l : List β => l.headD d) := by
  refine ⟨fun x => if x.isEmpty then bitEncode d else firstFrame x,
    polyIte polyIsEmpty (polyConst _) polyFirstFrame, ?_⟩
  intro l
  cases l with
  | nil => rfl
  | cons a l =>
    rw [PolyRaw.encode_cons]
    have he : (delimit (bitEncode a) ++ bitEncode l).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro h
      have := congrArg List.length h
      simp at this
    simp [he, firstFrame_delimit]

private theorem rawGet (d : β) : PolyRaw (fun p : List β × ℕ => p.1.getD p.2 d) := by
  refine (PolyRaw.dropTakeOne.comp (rawHead d)).congr fun ⟨l, i⟩ => ?_
  simp [List.headD_eq_head?_getD, List.getD_eq_getElem?_getD, List.head?_eq_getElem?]

private theorem rawFilter {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun x => (l x).filter (p x)) := by
  refine (PolyRaw.listFlatMap (f := fun x b => if p x b then [b] else [])
    hl (PolyRaw.ite hp (PolyRaw.singleton PolyRaw.snd) PolyRaw.nil)).congr ?_
  intro x
  induction l x with
  | nil => rfl
  | cons b bs ih => by_cases h : p x b <;> simp [h, ih]

private theorem rawEmpty : PolyRaw (fun l : List β => l.isEmpty) := by
  refine ⟨fun x => [x.isEmpty], polyBit polyIsEmpty, ?_⟩
  intro l
  cases l with
  | nil => rfl
  | cons a l =>
    rw [PolyRaw.encode_cons, PolyRaw.encode_bool]
    change [_] = [false]
    rw [List.cons.injEq]
    refine ⟨?_, rfl⟩
    rw [List.isEmpty_eq_false_iff]
    intro h
    have := congrArg List.length h
    simp at this

private theorem rawAll {l : α → List β} {p : α → β → Bool} (hl : PolyRaw l)
    (hp : PolyRaw (fun z : α × β => p z.1 z.2)) :
    PolyRaw (fun x => (l x).all (p x)) := by
  have hn := (PolyRaw.ite hp (PolyRaw.const false) (PolyRaw.const true)).congr
    (g := fun z : α × β => !(p z.1 z.2)) fun z => by cases p z.1 z.2 <;> rfl
  refine ((rawFilter (p := fun x b => !(p x b)) hl hn).comp rawEmpty).congr fun x => ?_
  induction l x with
  | nil => rfl
  | cons b bs ih => by_cases h : p x b <;> simp [h, ih]

private theorem length_le_pair (a : α) (b : β) :
    (bitEncode a).length ≤ (bitEncode (a, b)).length := by
  simp [PolyRaw.encode_pair]
  omega

end

private theorem raw_sourceLiteral : PolyRaw (fun z : CNF × ℕ => sourceLiteral z.1 z.2) := by
  have hc := (PolyRaw.fst.pair (rawBin natDiv_raw PolyRaw.snd (PolyRaw.const 3))).comp
    (rawGet ([] : CNFClause))
  exact (hc.pair (rawBin natMod_raw PolyRaw.snd (PolyRaw.const 3))).comp (rawGet (0, false))

private theorem raw_names : PolyRaw names := by
  exact PolyRaw.listMap (f := fun (_ : CNF) (l : Literal) => l.1) PolyRaw.flatten
    (PolyRaw.snd.comp PolyRaw.fst)

private theorem raw_representative : PolyRaw (fun z : List ℕ × ℕ =>
    representative z.1 z.2) := by
  have hs : PolyRaw (fun p : (List ℕ × ℕ) × (ℕ × ℕ) =>
      if p.2.1 = p.1.2 then [p.2.2] else []) :=
    rawIf (rawEq (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp PolyRaw.snd))
      (PolyRaw.singleton (PolyRaw.snd.comp PolyRaw.snd)) PolyRaw.nil
  exact (PolyRaw.listFlatMapIdx (f := fun z wj => if wj.1 = z.2 then [wj.2] else [])
    PolyRaw.fst hs).comp (rawHead 0)

private theorem raw_compactLiteral : PolyRaw (fun z : CNF × ℕ => compactLiteral z.1 z.2) :=
  (((PolyRaw.fst.comp raw_names).pair (raw_sourceLiteral.comp PolyRaw.fst)).comp
    raw_representative).pair (raw_sourceLiteral.comp PolyRaw.snd)

private theorem raw_validInput : PolyRaw validInput := by
  let d : SatInstance × CNFClause → List Literal := Prod.snd
  have hd : PolyRaw d := PolyRaw.snd
  have hlt : PolyRaw (fun z : (SatInstance × CNFClause) × Literal =>
      decide (z.2.1 < z.1.1.1)) :=
    rawBin PolyRaw.natLt (PolyRaw.snd.comp PolyRaw.fst) (PolyRaw.fst.comp (PolyRaw.fst.comp PolyRaw.fst))
  have hr : PolyRaw (fun z : (SatInstance × CNFClause) × Literal => z.2.2) :=
    PolyRaw.snd.comp PolyRaw.snd
  have hn : PolyRaw (fun z : (SatInstance × CNFClause) × Literal => !z.2.2) :=
    (PolyRaw.ite hr (PolyRaw.const false) (PolyRaw.const true)).congr
      (fun z => by cases z.2.2 <;> rfl)
  apply rawAll (p := fun (i : SatInstance) c => (c.length == 3) &&
    (c.all fun l => decide (l.1 < i.1)) && ((c.all Prod.snd) || (c.all fun l => !l.2)))
    PolyRaw.snd
  have he := (rawEq (hd.comp PolyRaw.length) (PolyRaw.const 3)).congr
    (g := fun z : SatInstance × CNFClause => z.2.length == 3) fun z => by
      rw [Bool.eq_iff_iff]
      simp [d]
  exact PolyRaw.boolOp (· && ·) (PolyRaw.boolOp (· && ·) he
    (rawAll (p := fun z l => decide (l.1 < z.1.1)) hd hlt))
    (PolyRaw.boolOp (· || ·) (rawAll (p := fun _ l => l.2) hd hr)
      (rawAll (p := fun _ l => !l.2) hd hn))

private theorem raw_occurrences : PolyRaw occurrences := rawBin natMul_raw (PolyRaw.const 3) PolyRaw.id

private theorem raw_depth : PolyRaw depth := raw_occurrences.comp PolyRaw.succ

private theorem raw_width : PolyRaw width :=
  (rawBin natMul_raw (PolyRaw.const 2) raw_depth).comp PolyRaw.succ

private theorem raw_side : PolyRaw side :=
  rawBin natAdd_raw (rawBin natAdd_raw (rawBin natMul_raw ((rawBin natMul_raw (PolyRaw.const 2) raw_occurrences).comp PolyRaw.succ)
    raw_width) raw_depth) (PolyRaw.const 2)

private theorem raw_capacity : PolyRaw capacity :=
  rawBin natAdd_raw (rawBin natAdd_raw PolyRaw.id raw_occurrences) (rawBin natMul_raw raw_side raw_side)

private theorem raw_block : PolyRaw block := by
  have hb : PolyRaw Bool.toNat :=
    (PolyRaw.ite PolyRaw.id (PolyRaw.const 1) (PolyRaw.const 0)).congr
      (fun b => by cases b <;> rfl)
  exact rawBin natAdd_raw (rawBin natMul_raw (PolyRaw.const 2) PolyRaw.fst) (PolyRaw.snd.comp hb)

private theorem raw_readBoard :
    PolyRaw (fun z : CNF × (ℕ × ℕ) => readBoard z.1.length (compactLiteral z.1) z.2) := by
  have hm : PolyRaw (fun z : CNF × (ℕ × ℕ) => z.1.length) := PolyRaw.fst.comp PolyRaw.length
  have hr : PolyRaw (fun z : CNF × (ℕ × ℕ) => z.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hp : PolyRaw (fun z : CNF × (ℕ × ℕ) => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hn := hm.comp raw_occurrences
  have hw := hm.comp raw_width
  have hd := hm.comp raw_depth
  have hL := hm.comp raw_side
  have hdiv := rawBin natDiv_raw hp hw
  have hmod := rawBin natMod_raw hp hw
  have hl := ((PolyRaw.fst.pair hmod).comp raw_compactLiteral).comp raw_block
  exact rawIf
    (rawAnd (rawEq hr (PolyRaw.const 1)) (rawAnd (rawEq hmod hd)
      (rawBin PolyRaw.natLt hdiv (rawBin natMul_raw (PolyRaw.const 2) hn))))
    ((rawBin natAdd_raw hm (rawBin natDiv_raw hdiv (PolyRaw.const 2))).comp PolyRaw.succ |>.pair
      (rawBin natMod_raw hdiv (PolyRaw.const 2)))
    (rawIf (rawAnd (rawEq hr (hd.comp PolyRaw.succ))
      (rawAnd (rawBin PolyRaw.natLt hmod hn) (rawEq hdiv hl)))
      (((rawBin natDiv_raw hmod (PolyRaw.const 3)).comp PolyRaw.succ).pair (rawBin natMod_raw hmod (PolyRaw.const 3)))
      (((rawBin natAdd_raw (rawBin natAdd_raw hm hn) (rawBin natAdd_raw (rawBin natMul_raw hL hr) hp)).comp PolyRaw.succ).pair
        (PolyRaw.const 0)))

private noncomputable def depthBound : Polynomial ℕ := 3 * Polynomial.X + 1

private noncomputable def sideBound : Polynomial ℕ :=
  (6 * Polynomial.X + 1) * (2 * depthBound + 1) + depthBound + 2

private noncomputable def capacityBound : Polynomial ℕ := 4 * Polynomial.X + sideBound * sideBound

private theorem eval_sideBound (k : ℕ) : sideBound.eval k = side k := by
  simp [sideBound, depthBound, side, width, depth, occurrences]
  omega

private theorem eval_capacityBound (k : ℕ) : capacityBound.eval k = capacity k := by
  simp [capacityBound, eval_sideBound, capacity, occurrences]
  omega

private theorem raw_pyramid :
    PolyRaw (fun φ : CNF => pyramid φ.length (compactLiteral φ)) := by
  have hb := fun φ : CNF => PolyRaw.length_le_encode_list φ
  have hr : PolyRaw (fun φ : CNF => List.range (side φ.length)) :=
    PolyRaw.range (PolyRaw.length.comp raw_side) sideBound fun φ => by
      rw [← eval_sideBound]
      exact TM2Composition.eval_mono _ (hb φ)
  have hp : PolyRaw (fun z : CNF × ℕ => List.range (side z.1.length - z.2)) :=
    PolyRaw.range (rawBin natSub_raw (PolyRaw.fst.comp (PolyRaw.length.comp raw_side)) PolyRaw.snd)
      sideBound fun z => by
        refine (Nat.sub_le _ _).trans ?_
        rw [← eval_sideBound]
        exact TM2Composition.eval_mono _ ((hb z.1).trans (length_le_pair z.1 z.2))
  have hf : PolyRaw (fun z : (CNF × ℕ) × ℕ =>
      readBoard z.1.1.length (compactLiteral z.1.1) (z.1.2, z.2)) :=
    ((PolyRaw.fst.comp PolyRaw.fst).pair
      ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd)).comp raw_readBoard
  have row := PolyRaw.listMap (f := fun z p => readBoard z.1.length (compactLiteral z.1) (z.2, p))
    hp hf
  exact (PolyRaw.listMap (f := fun φ j =>
    (List.range (side φ.length - j)).map fun p => readBoard φ.length (compactLiteral φ) (j, p))
    hr row).congr fun φ => by simp [pyramid, triangle, List.map_map, Function.comp_def]

private theorem raw_pool : PolyRaw (fun φ : CNF => pool (capacity φ.length)) := by
  have hr : PolyRaw (fun φ : CNF => List.range (capacity φ.length)) :=
    PolyRaw.range (PolyRaw.length.comp raw_capacity) capacityBound fun φ => by
      rw [← eval_capacityBound]
      exact TM2Composition.eval_mono _ (PolyRaw.length_le_encode_list φ)
  have group : PolyRaw (fun r : ℕ => (List.range 4).map fun s => (r + 1, s)) :=
    PolyRaw.listMap (f := fun r s => (r + 1, s)) (PolyRaw.const (List.range 4))
      ((PolyRaw.fst.comp PolyRaw.succ).pair PolyRaw.snd)
  exact PolyRaw.listFlatMap (f := fun _ r => (List.range 4).map fun s => (r + 1, s))
    hr (PolyRaw.snd.comp group)

private theorem raw_phase : PolyRaw (fun z : ℕ × (ℕ × ℕ) => phase z.1 z.2) := by
  have hm : PolyRaw (fun z : ℕ × (ℕ × ℕ) => z.1) := PolyRaw.fst
  have hr : PolyRaw (fun z : ℕ × (ℕ × ℕ) => z.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have hs : PolyRaw (fun z : ℕ × (ℕ × ℕ) => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  have hb := rawBin natAdd_raw hm (hm.comp raw_occurrences)
  have hL := hm.comp raw_side
  have hd := (hm.comp raw_depth).comp PolyRaw.succ
  have hzero := rawEq hs (PolyRaw.const 0)
  exact rawIf (rawBin natLe_raw hr hm)
    (rawIf (rawEq hs (PolyRaw.const 3)) (PolyRaw.const 0)
      (rawIf hzero (PolyRaw.const 4) (PolyRaw.const 7)))
    (rawIf (rawBin natLe_raw hr hb)
      (rawIf (rawBin natLe_raw (PolyRaw.const 2) hs) (PolyRaw.const 0)
        (rawIf hzero (PolyRaw.const 2) (PolyRaw.const 5)))
      (rawIf hzero
        (rawIf (rawBin natLe_raw hr (rawBin natAdd_raw hb hL)) (PolyRaw.const 1) (PolyRaw.const 3))
        (rawIf (rawEq hs (PolyRaw.const 1))
          (rawIf (rawBin natLe_raw hr (rawBin natAdd_raw hb (rawBin natMul_raw hL hd))) (PolyRaw.const 6) (PolyRaw.const 8))
          (PolyRaw.const 9))))

set_option maxHeartbeats 600000 in
-- The stock scan combines two nested list traversals with the phase test.
private theorem raw_stockKeys : PolyRaw (fun φ : CNF => stockKeys φ.length) := by
  have hphase : PolyRaw (fun z : (CNF × ℕ) × (ℕ × ℕ) => phase z.1.1.length z.2) :=
    (((PolyRaw.fst.comp PolyRaw.fst).comp PolyRaw.length).pair PolyRaw.snd).comp raw_phase
  have h : PolyRaw (fun z : (CNF × ℕ) × (ℕ × ℕ) => phase z.1.1.length z.2 == z.1.2) :=
    (rawEq hphase (PolyRaw.fst.comp PolyRaw.snd)).congr fun _ => by
      rw [Bool.eq_iff_iff]
      simp
  have hf := rawFilter (p := fun (z : CNF × ℕ) c => phase z.1.length c == z.2)
    (PolyRaw.fst.comp raw_pool) h
  exact PolyRaw.listFlatMap (f := fun (φ : CNF) p =>
    (pool (capacity φ.length)).filter fun c => phase φ.length c == p)
    (PolyRaw.const (List.range 10)) hf

private theorem raw_deckSize : PolyRaw (fun φ : CNF => 2 * capacity φ.length) :=
  rawBin natMul_raw (PolyRaw.const 2) (PolyRaw.length.comp raw_capacity)

private theorem raw_high :
    PolyRaw (fun φ : CNF => (stockKeys φ.length).map (mirror φ.length)) := by
  have h : PolyRaw (fun z : CNF × (ℕ × ℕ) => mirror z.1.length z.2) :=
    (rawBin natSub_raw ((PolyRaw.fst.comp raw_deckSize).comp PolyRaw.succ)
      (PolyRaw.snd.comp PolyRaw.fst)).pair (PolyRaw.snd.comp PolyRaw.snd)
  exact PolyRaw.listMap (f := fun (φ : CNF) c => mirror φ.length c) raw_stockKeys h

private theorem raw_cardNe : PolyRaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1 != z.2) := by
  have h₁ : PolyRaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.1) := PolyRaw.fst.comp PolyRaw.fst
  have h₂ : PolyRaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.1.2) := PolyRaw.fst.comp PolyRaw.snd
  have h₃ : PolyRaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.1) := PolyRaw.snd.comp PolyRaw.fst
  have h₄ : PolyRaw (fun z : (ℕ × ℕ) × (ℕ × ℕ) => z.2.2) := PolyRaw.snd.comp PolyRaw.snd
  exact (PolyRaw.boolOp (fun a b => !(a && b)) (rawEq h₁ h₃) (rawEq h₂ h₄)).congr fun z => by
    rcases z with ⟨⟨p, q⟩, r, s⟩
    rw [Bool.eq_iff_iff]
    by_cases h : p = r <;> simp [h]

private theorem raw_notContains : PolyRaw (fun z : List (ℕ × ℕ) × (ℕ × ℕ) => !z.1.contains z.2) := by
  have hne : PolyRaw (fun z : (List (ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ) => z.2 != z.1.2) :=
    (PolyRaw.snd.pair (PolyRaw.fst.comp PolyRaw.snd)).comp raw_cardNe
  refine (rawAll (p := fun (z : List (ℕ × ℕ) × (ℕ × ℕ)) c => c != z.2) PolyRaw.fst hne).congr ?_
  intro z
  rw [Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
  constructor
  · intro hall hcontains
    exact bne_iff_ne.mp (hall _ (List.contains_iff_mem.mp hcontains)) rfl
  · intro habsent c hc
    exact bne_iff_ne.mpr fun e => habsent (List.contains_iff_mem.mpr (e ▸ hc))

private theorem raw_spare :
    PolyRaw (fun φ : CNF => (pool (capacity φ.length)).filter fun c =>
      !(pyramid φ.length (compactLiteral φ)).flatten.contains c) := by
  have hflat := raw_pyramid.comp PolyRaw.flatten
  exact rawFilter (p := fun (φ : CNF) c =>
    !(pyramid φ.length (compactLiteral φ)).flatten.contains c) raw_pool
      (((PolyRaw.fst.comp hflat).pair PolyRaw.snd).comp raw_notContains)

private theorem raw_layout :
    PolyRaw (fun φ : CNF => layout φ.length (compactLiteral φ)) := by
  unfold layout
  exact raw_deckSize.pair (raw_pyramid.pair (raw_high.append raw_spare))

private theorem poly_reduce : IsPolyTime reduce := by
  have hcnf := polyCanonical_list (polyCanonical_list (polyCanonical_prod
    polyCanonical_nat polyCanonical_bool))
  have hd := polyDecodable_list (polyDecodable_list (polyDecodable_prod
    polyDecodable_nat polyDecodable_bool))
  have h := PolyRaw.ite raw_validInput (PolyRaw.snd.comp raw_layout) (PolyRaw.const rejected)
  exact (PolyRaw.decodeElim (polyCanonical_prod polyCanonical_nat hcnf)
    (polyDecodable_prod polyDecodable_nat hd) h rejected).comp polyEncode

/-- **SAT reduces to GENERALIZED PYRAMID SOLITAIRE.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Iwamoto and Matsui (2013). -/
public theorem satDec_polyManyOneRed_pyramidSolitaire :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pyramidSolitaireDec
    := by
  exact (MonotoneThreeSat.monotoneThreeSat_npComplete.2 _
    Cslib.Complexity.SatVerifier.Machine.satDec_mem_NP).trans
    ⟨reduce, poly_reduce, reduce_correct⟩

end MetaMathlibExt.Complexity.NPComplete.PyramidSolitaire
