/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiwayCutPlanarHardness.Rims

/-! # Exact costs and lower bounds for interactions between wheels -/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut

open Finset

/-- The bits in a tile describe every rim label there. -/
def Board.represents (b : Board) (f : ℕ → ℕ) (i j : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ v < 8, b.uniform f i j v (x v)

/-- Preferred center label: match the first satellite if its endpoint is zero and the second
otherwise. Only negative links need a center. -/
def Board.best (b : Board) (f : ℕ → ℕ) (i j k : ℕ) (x : Bool) : Prop :=
  f (b.atPos (82+k) i (j+1)) = if x then b.atPos (27+k) i (j+1) else b.atPos (8+k) i (j+1)

/-- For `0 ≤ k < 19`, center `k` takes the preferred label, using the first port's bit for
an internal link (`k < 16`) and the north bit otherwise. Only negative links use the label. -/
def Board.centers (b : Board) (f : ℕ → ℕ) (i j : ℕ) (x : ℕ → Bool) : Prop :=
  ∀ k < 19, b.best f i j k (x (if k < 16 then owner (ports k).1 else 0))

private def crossing (w u v : ℕ) : ℕ := if u = v then 0 else w

private def junction (w a d q u v : ℕ) : ℕ :=
  crossing 512 q a + crossing 512 q d + crossing w q u + crossing w q v

private theorem junction_floor {a d : ℕ} (had : a ≠ d) (q w u v : ℕ) :
    512 ≤ junction w a d q u v := by
  unfold junction crossing; split_ifs <;> omega

private theorem junction_cost {a d u v : ℕ} (had : a ≠ d) (hua : u ≠ a) (hud : u ≠ d)
    (hva : v ≠ a) (hvd : v ≠ d) {w : ℕ} (hw : w ≤ 4) (q : ℕ) (x y : Bool) :
    let c := junction w a d q (if x then u else a) (if y then v else d)
    let m := 512 + w * (1 + (x && y).toNat)
    m ≤ c ∧ (q = (if x then d else a) → c = m) := by
  cases x <;> cases y <;> simp only [junction, crossing, Bool.false_eq_true, ↓reduceIte,
    Bool.false_and, Bool.true_and, Bool.toNat_false, Bool.toNat_true, add_zero, mul_one] <;>
    split_ifs <;> omega

variable {b : Board} {i j k : ℕ} {f : ℕ → ℕ} {x : ℕ → Bool}

private theorem Board.link_pins (hi : i < b.m) (hj : j < 2 * b.n) (hk : k < 19)
    (hp : Pinned (b.area * 46) f) :
    let a := b.atPos (8+k) i (j+1)
    let d := b.atPos (27+k) i (j+1)
    f a = a ∧ f d = d ∧ a ≠ d ∧ (b.coords a).1 = 8+k ∧ (b.coords d).1 = 27+k := by
  have hj' : j+1 ≤ 2 * b.n+1 := by omega
  refine ⟨hp.2 _ (b.atPos_lt hi.le hj' (by omega)), hp.2 _ (b.atPos_lt hi.le hj' (by omega)),
    ?_, by rw [b.coords_atPos hi.le hj'], by rw [b.coords_atPos hi.le hj']⟩
  intro h
  have he := congrArg b.coords h
  rw [b.coords_atPos hi.le hj', b.coords_atPos hi.le hj'] at he
  have := (Prod.mk.inj he).1
  omega

private theorem Board.negative_charge (hi : i < b.m) (hj : j < 2 * b.n) (hk : k < 19)
    (hp : Pinned (b.area * 46) f) {w : ℤ} (hw : w < 0) :
    charge f (b.connector i (j+1) k w) = junction w.natAbs (b.atPos (8+k) i (j+1))
      (b.atPos (27+k) i (j+1)) (f (b.atPos (82+k) i (j+1)))
      (f (b.link i (j+1) k).1) (f (b.link i (j+1) k).2) := by
  obtain ⟨ha, hd, _⟩ := Board.link_pins hi hj hk hp
  simp only [connector, hw, ↓reduceIte, charge_append, charge_repeat, ha, hd, junction, crossing]

private theorem Board.connector_floor (hi : i < b.m) (hj : j < 2 * b.n) (hk : k < 19)
    (hp : Pinned (b.area * 46) f) (w : ℤ) :
    (if w < 0 then 512 else 0) ≤ charge f (b.connector i (j+1) k w) := by
  split
  next hw =>
    rw [Board.negative_charge hi hj hk hp hw]
    exact junction_floor (Board.link_pins hi hj hk hp).2.2.1 ..
  next => exact Nat.zero_le _

private theorem Board.connector_spec (hi : i < b.m) (hj : j < 2 * b.n) (hk : k < 19)
    (hp : Pinned (b.area * 46) f) {w : ℤ} (hw : w.natAbs ≤ 4) {u v : ℕ}
    (hu : (b.coords u).1 < 8) (hv : (b.coords v).1 < 8) (huv : u ≠ v) (x y : Bool)
    (h₁ : f (b.link i (j + 1) k).1 = if x then u else b.atPos (8 + k) i (j + 1))
    (h₂ : f (b.link i (j + 1) k).2 = if y then v else
      b.atPos ((if w < 0 then 27 else 8) + k) i (j + 1)) :
    linkCost w x y ≤ charge f (b.connector i (j+1) k w) ∧
    ((w < 0 → b.best f i j k x) → charge f (b.connector i (j+1) k w) = linkCost w x y) := by
  obtain ⟨_, _, had, ha, hd⟩ := Board.link_pins hi hj hk hp
  have hua : u ≠ b.atPos (8+k) i (j+1) := by intro he; rw [he, ha] at hu; omega
  have hva : v ≠ b.atPos (8+k) i (j+1) := by intro he; rw [he, ha] at hv; omega
  by_cases hn : w < 0
  · have hud : u ≠ b.atPos (27+k) i (j+1) := by intro he; rw [he, hd] at hu; omega
    have hvd : v ≠ b.atPos (27+k) i (j+1) := by intro he; rw [he, hd] at hv; omega
    simp only [hn, ↓reduceIte] at h₂
    rw [Board.negative_charge hi hj hk hp hn, h₁, h₂]
    simp only [linkCost, hn, ↓reduceIte, true_implies, best]
    exact junction_cost had hua hud hva hvd hw _ x y
  · simp only [hn, ↓reduceIte] at h₂
    cases x <;> cases y <;>
      simp [connector, linkCost, hn, charge_repeat, h₁, h₂, huv, hua, Ne.symm hva]

private abbrev socket (k s : ℕ) : Prop :=
  s ≠ 13 ∧ s ≠ 14 ∧ s ≠ 20 ∧ s ≠ 24 ∧ s ∈ rim (owner s) ∧
  (List.range 16).findIdx (fun l => (ports l).1 == s || (ports l).2 == s) = k

private theorem socket_spec (hk : k < 16) : socket k (ports k).1 ∧ socket k (ports k).2 ∧
    (ports k).2 ≠ (ports k).1 ∧ ∀ a, (coeff a k).natAbs ≤ 4 := by
  have h : (List.range 16).all (fun i => by
      exact decide (socket i (ports i).1 ∧ socket i (ports i).2 ∧
        (ports i).2 ≠ (ports i).1 ∧ ∀ a, (coeff a i).natAbs ≤ 4)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk))

private theorem Board.local_link (hi : i < b.m) (hj : j < 2 * b.n) (hk : k < 16)
    (hp : Pinned (b.area * 46) f) (hx : b.represents f i j x) :
    let w := coeff (b.flag i j) k
    let m := linkCost w (x (owner (ports k).1)) (x (owner (ports k).2))
    m ≤ charge f (b.connector i (j+1) k w) ∧
    (b.centers f i j x → charge f (b.connector i (j+1) k w) = m) := by
  obtain ⟨h₁, h₂, hne, hw⟩ := socket_spec hk
  obtain ⟨hu, hv, huv⟩ := port_owners hk
  obtain ⟨_, eu⟩ := Board.hub_spec hi hj hu
  obtain ⟨_, ev⟩ := Board.hub_spec hi hj hv
  have hlink : b.link i (j+1) k =
      (b.point i (j+1) (ports k).1, b.point i (j+1) (ports k).2) := by
    simp [link, show k ≠ 16 by omega, show k ≠ 17 by omega, show k ≠ 18 by omega]
  have he : b.point i (j+1) (owner (ports k).1) ≠ b.point i (j+1) (owner (ports k).2) := by
    intro eq; rw [eq, ev] at eu; exact huv (congrArg Prod.fst eu.symm)
  obtain ⟨ha, hb, hc, hd, hs, ht⟩ := h₁
  obtain ⟨ha', hb', hc', hd', hs', ht'⟩ := h₂
  have spec := Board.connector_spec hi hj (by omega : k < 19) hp (hw (b.flag i j))
    (by rw [eu]; exact hu) (by rw [ev]; exact hv) he (x (owner (ports k).1))
    (x (owner (ports k).2)) (by
      rw [hlink]
      simp only [hx _ hu _ hs, sat, ha, hb, hc, hd, ht, beq_eq_false_iff_ne.mpr hne,
        Bool.and_false, Bool.false_eq_true, ↓reduceIte]) (by
      rw [hlink]
      simp only [hx _ hv _ hs', sat, ha', hb', hc', hd', ht', beq_self_eq_true,
        Bool.and_true, decide_eq_true_eq, ↓reduceIte])
  exact ⟨spec.1, fun h => spec.2 (fun _ => by simpa only [hk, ↓reduceIte] using h k (by omega))⟩

private theorem base_cost :
    ((List.range 8).map (fun v => (rim v).length * 640)).sum = 36 * 640 := by
  decide +kernel

/-- For `i < b.m` and `j < 2 * b.n`, if a labeling pinned to the first `b.area * 46` vertices
represents `x` at tile `(i,j)`, the tile charge is at least the energy of `x` for that tile's
flag, with equality if the center labels satisfy `b.centers f i j x`. -/
theorem Board.tile_cost (hi : i < b.m) (hj : j < 2 * b.n) (hp : Pinned (b.area * 46) f)
    (hx : b.represents f i j x) :
    energy (b.flag i j) x ≤ charge f (b.tile i j) ∧
      (b.centers f i j x → charge f (b.tile i j) = energy (b.flag i j) x) := by
  have hw : ((List.range 8).map fun v => charge f (b.wheel i j v)).sum =
      36 * 640 + ((List.range 8).map fun v => if x v then 0 else bonus (b.flag i j) v).sum := by
    rw [← base_cost, ← List.sum_map_add]
    exact congrArg List.sum (List.map_congr_left fun v hv =>
      Board.wheel_eq hi hj (List.mem_range.mp hv) hp (hx v (List.mem_range.mp hv)))
  rw [tile, charge_append, charge_flat, charge_flat, hw, energy]
  constructor
  · apply Nat.add_le_add_left
    apply List.sum_le_sum
    exact fun k hk => (Board.local_link hi hj (List.mem_range.mp hk) hp hx).1
  · intro h
    rw [Nat.add_left_cancel_iff]
    apply congrArg List.sum
    exact List.map_congr_left fun k hk => (Board.local_link hi hj (List.mem_range.mp hk) hp hx).2 h

/-- For `i < b.m` and `j < 2 * b.n`, a labeling pinned to the first `b.area * 46` vertices
representing no assignment at tile `(i,j)` incurs at least the tile's fee plus 16. -/
theorem Board.tile_excess (hi : i < b.m) (hj : j < 2 * b.n) (hp : Pinned (b.area * 46) f)
    (h : ¬∃ x, b.represents f i j x) :
    fee (b.flag i j) + 16 ≤ charge f (b.tile i j) := by
  have bad : ∃ v < 8, ¬∃ t, b.uniform f i j v t := by
    by_contra! hall
    apply h
    have ht (v : ℕ) : ∃ t, v < 8 → b.uniform f i j v t := by
      by_cases hv : v < 8
      · obtain ⟨t, he⟩ := hall v hv
        exact ⟨t, fun _ => he⟩
      · exact ⟨false, fun h => (hv h).elim⟩
    exact ⟨fun v => (ht v).choose, fun v => (ht v).choose_spec⟩
  obtain ⟨s, hs, hn⟩ := bad
  have hw : 36 * 640 + 128 ≤ ((List.range 8).map fun v => charge f (b.wheel i j v)).sum := by
    have eq : 128 = ((List.range 8).map fun v => if v = s then 128 else 0).sum := by
      rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
      simp [hs]
    rw [← base_cost, eq, ← List.sum_map_add]
    apply List.sum_le_sum
    intro v hv
    rw [List.mem_range] at hv
    rcases Board.wheel_bound hi hj hv hp with ⟨t, ht⟩ | he
    · have hne : v ≠ s := fun eq => hn ⟨t, eq ▸ ht⟩
      rw [Board.wheel_eq hi hj hv hp ht]
      simp [hne]
    · have hle : (if v = s then 128 else 0) ≤ 128 := by split <;> decide
      exact (Nat.add_le_add_left hle _).trans he
  have hc := List.sum_le_sum (l := List.range 16)
    (f := fun k => if coeff (b.flag i j) k < 0 then 512 else 0)
    (g := fun k => charge f (b.connector i (j+1) k (coeff (b.flag i j) k)))
    (fun k hk => Board.connector_floor hi hj (by have := List.mem_range.mp hk; omega) hp _)
  have margin : ∀ a : Bool, fee a + 16 ≤ 36 * 640 + 128 +
      ((List.range 16).map fun k => if coeff a k < 0 then 512 else 0).sum := by decide +kernel
  rw [tile, charge_append, charge_flat, charge_flat]
  exact (margin _).trans (Nat.add_le_add hw hc)

private theorem pins_cost (f : ℕ → ℕ) (u v h d : ℕ) :
    charge f [(u, h), (v, d)] = (if f u = f h then 0 else 1) + (if f v = f d then 0 else 1) := by
  exact (charge_append f [(u,h)] [(v,d)]).trans (congrArg₂ Nat.add
    (charge_repeat f 1 (u,h)) (charge_repeat f 1 (v,d)))

private theorem equality_test {a c h d z : ℕ} (hh : f h = h) (hd : f d = d) (hhd : h ≠ d)
    (hhz : h ≠ z) (hdz : d ≠ z) (x y : Bool)
    (ha : f a = if x then h else z) (hc : f c = if y then d else z) :
    charge f ([(a,h), (c,d)] ++ List.replicate 2 (a,c)) = 2 + (x != y).toNat := by
  rw [charge_append, pins_cost, charge_repeat]
  cases x <;> cases y <;> simp [ha, hc, hh, hd, hhd, hhz, Ne.symm hhz, Ne.symm hdz]

/-- For `i < b.m` and `j + 1 < 2 * b.n`, if a labeling pinned to the first `b.area * 46`
vertices represents `x` and `y` in row `i` at columns `j` and `j + 1`, the horizontal test costs
two if `x 3 = y 1` and three otherwise. -/
theorem Board.horizontal (hi : i < b.m) (hj : j + 1 < 2 * b.n) (hp : Pinned (b.area * 46) f)
    {y : ℕ → Bool} (hx : b.represents f i j x) (hy : b.represents f i (j + 1) y) :
    charge f (b.test i (j+1) 17) = 2 + (x 3 != y 1).toNat := by
  have hj' : j < 2 * b.n := by omega
  obtain ⟨h₁, hc⟩ := Board.hub_spec hi hj' (by decide : 3 < 8)
  obtain ⟨h₂, hd⟩ := Board.hub_spec hi hj (by decide : 1 < 8)
  have hne : b.point i (j+1) 3 ≠ b.point i (j+1+1) 1 := by
    intro eq; rw [eq, hd] at hc; exact absurd (Prod.mk.inj hc).1 (by decide)
  exact equality_test (hp.2 _ h₁) (hp.2 _ h₂) hne
    (Board.hub_ne_sat hi hj' (by decide : 3 < 8) 24)
    (Board.hub_ne_sat hi hj (by decide : 1 < 8) 14) (x 3) (y 1)
    (hx 3 (by decide) 24 (by decide)) (hy 1 (by decide) 14 (by decide))

/-- For `i + 1 < b.m` and `j < 2 * b.n`, if a labeling pinned to the first `b.area * 46`
vertices represents `x` and `y` in column `j` at rows `i` and `i + 1`, the vertical test costs
two if `x 2 = y 0` and three otherwise. -/
theorem Board.vertical (hi : i + 1 < b.m) (hj : j < 2 * b.n) (hp : Pinned (b.area * 46) f)
    {y : ℕ → Bool} (hx : b.represents f i j x) (hy : b.represents f (i + 1) j y) :
    charge f (b.test i (j+1) 16) = 2 + (x 2 != y 0).toNat := by
  have hi' : i < b.m := by omega
  obtain ⟨h₁, hc⟩ := Board.hub_spec hi' hj (by decide : 2 < 8)
  obtain ⟨h₂, hd⟩ := Board.hub_spec hi hj (by decide : 0 < 8)
  have hne : b.point i (j+1) 2 ≠ b.point (i+1) (j+1) 0 := by
    intro eq; rw [eq, hd] at hc; exact absurd (Prod.mk.inj hc).1 (by decide)
  have hs : b.sat (i+1) j 13 = b.sat i j 20 := by simp [sat]
  exact equality_test (hp.2 _ h₁) (hp.2 _ h₂) hne
    (Board.hub_ne_sat hi' hj (by decide : 2 < 8) 20)
    (hs ▸ Board.hub_ne_sat hi hj (by decide : 0 < 8) 13) (x 2) (y 0)
    (hx 2 (by decide) 20 (by decide)) (by simpa [link, hs] using hy 0 (by decide) 13 (by decide))

/-- For `i < b.m` and `0 < b.n`, if a labeling pinned to the first `b.area * 46` vertices
represents `x` and `y` at the first and last tiles of row `i`, the end charge counts the true
bits among `x 1` and `!y 3`. -/
theorem Board.ends_cost (hi : i < b.m) (hn : 0 < b.n) (hp : Pinned (b.area * 46) f)
    {y : ℕ → Bool} (hx : b.represents f i 0 x) (hy : b.represents f i (2 * b.n - 1) y) :
    charge f (b.ends i) = (x 1).toNat + (!y 3).toNat := by
  have h₀ : 0 < 2 * b.n := by omega
  have hj : 2 * b.n-1 < 2 * b.n := by omega
  have ha := hp.2 _ (Board.sat_lt hi h₀ 14)
  have hb := hp.2 _ (Board.hub_spec hi hj (by decide : 3 < 8)).1
  have hx' := hx 1 (by decide) 14 (by decide)
  have hy' := hy 3 (by decide) 24 (by decide)
  have hl := Board.hub_ne_sat hi h₀ (by decide : 1 < 8) 14
  have hr := (Board.hub_ne_sat hi hj (by decide : 3 < 8) 24).symm
  have he : b.ends i = [(b.point i 1 14, b.sat i 0 14),
      (b.point i (2 * b.n-1+1) 24, b.point i (2 * b.n-1+1) 3)] := by
    rw [Nat.sub_add_cancel (show 1 ≤ 2 * b.n from h₀)]; rfl
  rw [he, pins_cost, ha, hb, hx', hy']
  cases x 1 <;> cases y 3 <;> simp [hl, hr]

/-- If `0 < b.m` and `k < b.n`, every labeling pinned to the first `b.area * 46` vertices pays
at least 512 for the top test of variable `k`. -/
theorem Board.top_floor (hm : 0 < b.m) (hk : k < b.n) (hp : Pinned (b.area * 46) f) :
    512 ≤ charge f (b.test 0 (2 * k+1) 18) := by
  have h : 512 ≤ charge f (b.connector 0 (2 * k+1) 18 (-2)) := by
    simpa using Board.connector_floor hm (by omega : 2 * k < 2 * b.n) (by decide : 18 < 19) hp (-2)
  exact h.trans ((Nat.le_add_left _ _).trans_eq (charge_append f _ _).symm)

/-- If `0 < b.m` and `k < b.n`, suppose a labeling pinned to the first `b.area * 46` vertices
represents `x` and `y` in the top row at columns `2 * k` and `2 * k + 1`. The top test has a
lower bound of 516 if `x 0 = y 0` and 515 otherwise, with equality if `b.centers f 0 (2 * k) x`
holds. -/
theorem Board.top_cost (hm : 0 < b.m) (hk : k < b.n) (hp : Pinned (b.area * 46) f)
    {y : ℕ → Bool} (hx : b.represents f 0 (2 * k) x) (hy : b.represents f 0 (2 * k + 1) y) :
    let m := 515 + (x 0 == y 0).toNat
    m ≤ charge f (b.test 0 (2 * k+1) 18) ∧
    (b.centers f 0 (2 * k) x → charge f (b.test 0 (2 * k+1) 18) = m) := by
  have hl : 2 * k < 2 * b.n := by omega
  have hr : 2 * k+1 < 2 * b.n := by omega
  obtain ⟨h₁, hc⟩ := Board.hub_spec hm hl (by decide : 0 < 8)
  obtain ⟨h₂, hd⟩ := Board.hub_spec hm hr (by decide : 0 < 8)
  have hne : b.point 0 (2 * k+1) 0 ≠ b.point 0 (2 * k+1+1) 0 := by
    intro eq; rw [eq, hd] at hc; have := (Prod.mk.inj (Prod.mk.inj hc).2).2; omega
  have hx' := hx 0 (by decide) 13 (by decide)
  have hy' := hy 0 (by decide) 13 (by decide)
  have hs := Board.connector_spec hm hl (by decide : 18 < 19) hp
    (by decide : (-2 : ℤ).natAbs ≤ 4) (by rw [hc]; simp) (by rw [hd]; simp) hne (x 0) (y 0)
    (by simpa [link, sat] using hx')
    (by simpa [link, sat, show (2 * k+1) % 2 = 1 by omega] using hy')
  let p := [(b.point 0 (2 * k+1) 13, b.point 0 (2 * k+1) 0),
    (b.point 0 (2 * k+1+1) 13, b.point 0 (2 * k+1+1) 0)]
  have he : charge f p + linkCost (-2) (x 0) (y 0) = 515 + (x 0 == y 0).toNat := by
    unfold p
    rw [pins_cost, hp.2 _ h₁, hp.2 _ h₂, hx', hy']
    have hl' := (Board.hub_ne_sat hm hl (by decide : 0 < 8) 13).symm
    have hr' := (Board.hub_ne_sat hm hr (by decide : 0 < 8) 13).symm
    cases x 0 <;> cases y 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, hl', hr'] <;> decide
  change _ ≤ charge f (p ++ b.connector 0 (2 * k+1) 18 (-2)) ∧ _
  simp only [show b.test 0 (2 * k+1) 18 = p ++ b.connector 0 (2 * k+1) 18 (-2) from rfl,
    charge_append, ← he]
  exact ⟨Nat.add_le_add_left hs.1 _, fun h =>
    congrArg (charge f p + ·) (hs.2 (fun _ => h 18 (by decide)))⟩

end MetaMathlibExt.Complexity.NPComplete.MultiwayCutPlanar.ArrayCut
