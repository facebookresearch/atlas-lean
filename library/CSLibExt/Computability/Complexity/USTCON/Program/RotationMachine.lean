/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.USTCON.Program.Labels

import Mathlib.Tactic.Ring

/-!
# The rotation map of Reingold's family on numbers

The vertices of the `t`-th graph of `reingoldFamily G₀ H e t` over `G₀` on `Fin N` and `H` on
`Fin (d⁴)` are numbered by `vtxNum`, the base vertex as the most significant digit and the
outermost digit in `Fin (d⁴)` as the least significant one; labels are numbered by
`finProdFinEquiv`.

* `rotN d bf hf t V L`: the rotation map of the `t`-th graph on numbers, by recursion on `t`, for a
  base rotation `bf` and a rotation `hf` of `H` on numbers (`hf (k d + i) = k' d + i'`);
  `rotN_spec`: it agrees with `reingoldFamily` through the numbering.
* `rotStep`: one step of a stack machine computing `rotN` without recursion, with states
  `(mode, level, vertex, label, stack)`; `rotStep_iterate_call`: from a call at level `u` the
  machine returns at level `u` after `rotSteps u` steps with the value of `rotN`, the stack below
  untouched; `rotInv_rotStep`: the machine preserves bounds on the state.
-/

@[expose] public section

namespace Cslib.Complexity.USTCON.Program

open MathlibExt.Combinatorics MathlibExt.Combinatorics.RotationMap

variable {d N : ℕ}

/-! ### Digits -/

/-- **Quotient and remainder of `a c + b`.** For `b < c`, `(a c + b) / c = a` and
`(a c + b) % c = b`. -/
private theorem divMod_mul_add {a b c : ℕ} (h : b < c) :
    (a * c + b) / c = a ∧ (a * c + b) % c = b :=
  (Nat.div_mod_unique (Nat.zero_lt_of_lt h)).2 ⟨by ring, h⟩

/-- **Quotient and remainder of `b + c a`.** For `b < c`, `(b + c a) / c = a` and
`(b + c a) % c = b`. -/
private theorem divMod_add_mul {a b c : ℕ} (h : b < c) :
    (b + c * a) / c = a ∧ (b + c * a) % c = b :=
  (Nat.div_mod_unique (Nat.zero_lt_of_lt h)).2 ⟨rfl, h⟩

/-- **Mixed-radix numbers are bounded.** For `a < n` and `b < c`, `a c + b < n c`. -/
private theorem mul_add_lt_mul {a b c n : ℕ} (ha : a < n) (hb : b < c) : a * c + b < n * c :=
  Nat.mul_comm c a ▸ Nat.mul_add_lt_mul_of_lt_of_lt ha hb

/-- **Two digits below `d`.** For `j < d` and `i < d`, `j + d i < d²`. -/
theorem add_mul_lt_sq {i j : ℕ} (hj : j < d) (hi : i < d) : j + d * i < d ^ 2 :=
  (Nat.add_mul_lt_mul_of_lt_of_lt hj hi).trans_eq (sq d).symm

/-- **Two digits below `d²`.** For `q < d²` and `r < d²`, `q + d² r < d⁴`. -/
theorem add_mul_lt_pow_four {q r : ℕ} (hq : q < d ^ 2) (hr : r < d ^ 2) :
    q + d ^ 2 * r < d ^ 4 :=
  (Nat.add_mul_lt_mul_of_lt_of_lt hq hr).trans_eq (by ring)

/-- **High digit below `d⁴`.** For `0 < d` and `k < d⁴`, `k / d² < d d`. -/
private theorem div_sq_lt (hd : 0 < d) {k : ℕ} (h : k < d ^ 4) : k / d ^ 2 < d * d :=
  (Nat.div_lt_iff_lt_mul (pow_pos hd 2)).2 (h.trans_eq (by ring))

/-- **Low digit below `d²`.** For `0 < d`, `k % d² < d d`. -/
private theorem mod_sq_lt (hd : 0 < d) (k : ℕ) : k % d ^ 2 < d * d :=
  (Nat.mod_lt _ (pow_pos hd 2)).trans_eq (sq d)

/-- **High digit of `a c + b`.** For `b : Fin c`, `(a c + b) / c = a`. -/
theorem mul_add_val_div {c : ℕ} (a : ℕ) (b : Fin c) : (a * c + b.val) / c = a :=
  (divMod_mul_add b.isLt).1

/-- **Low digit of `a c + b`.** For `b : Fin c`, `(a c + b) % c = b`. -/
private theorem mul_add_val_mod {c : ℕ} (a : ℕ) (b : Fin c) : (a * c + b.val) % c = b.val :=
  (divMod_mul_add b.isLt).2

/-! ### Numbers of vertices -/

/-- **The number of a vertex of Reingold's family.** `vtxNum 0 v = v` and
`vtxNum (t + 1) (w, k) = vtxNum t w * d⁴ + k`: the base vertex is the most significant digit. -/
def vtxNum : (t : ℕ) → ReingoldVertex (Fin N) (Fin (d ^ 4)) t → ℕ
  | 0, v => Fin.val (n := N) v
  | t + 1, x => vtxNum t x.1 * d ^ 4 + x.2.val

theorem vtxNum_lt : ∀ (t : ℕ) (v : ReingoldVertex (Fin N) (Fin (d ^ 4)) t),
    vtxNum t v < N * (d ^ 4) ^ t
  | 0, v => by rw [pow_zero, mul_one]; exact (show Fin N from v).isLt
  | t + 1, x =>
    calc vtxNum (t + 1) x = vtxNum t x.1 * d ^ 4 + x.2.val := rfl
      _ < N * (d ^ 4) ^ t * d ^ 4 := mul_add_lt_mul (vtxNum_lt t x.1) x.2.isLt
      _ = N * (d ^ 4) ^ (t + 1) := by ring

theorem vtxNum_injective : ∀ t : ℕ, Function.Injective (vtxNum (N := N) (d := d) t)
  | 0 => fun _ _ h => Fin.ext h
  | t + 1 => by
    rintro ⟨v, k⟩ ⟨w, l⟩ h
    change vtxNum t v * d ^ 4 + k.val = vtxNum t w * d ^ 4 + l.val at h
    have h1 := divMod_mul_add (a := vtxNum t v) k.isLt
    have h2 := divMod_mul_add (a := vtxNum t w) l.isLt
    rw [h] at h1
    exact Prod.ext (vtxNum_injective t (h1.1.symm.trans h2.1)) (Fin.ext (h1.2.symm.trans h2.2))

theorem vtxNum_mk (v : Fin N) (h : 0 < d ^ 4) : ∀ t : ℕ,
    vtxNum t (ReingoldVertex.mk v (⟨0, h⟩ : Fin (d ^ 4)) t) = v.val * (d ^ 4) ^ t
  | 0 => by change v.val = v.val * (d ^ 4) ^ 0; rw [pow_zero, mul_one]
  | t + 1 => by
    change vtxNum t (ReingoldVertex.mk v (⟨0, h⟩ : Fin (d ^ 4)) t) * d ^ 4 + 0 = _
    rw [vtxNum_mk v h t]; ring

theorem val_base : ∀ (t : ℕ) (v : ReingoldVertex (Fin N) (Fin (d ^ 4)) t),
    (ReingoldVertex.base t v).val = vtxNum t v / (d ^ 4) ^ t
  | 0, v => by
    change (show Fin N from v).val = (show Fin N from v).val / (d ^ 4) ^ 0
    rw [pow_zero, Nat.div_one]
  | t + 1, x => by
    change (ReingoldVertex.base t x.1).val = (vtxNum t x.1 * d ^ 4 + x.2.val) / (d ^ 4) ^ (t + 1)
    rw [val_base t x.1, pow_succ' (d ^ 4) t, ← Nat.div_div_eq_div_mul, mul_add_val_div]

/-! ### The pairing of labels on numbers -/

theorem val_labelEquiv (pq : (Fin d × Fin d) × (Fin d × Fin d)) :
    (labelEquiv d pq).val = (finProdFinEquiv pq.1).val * d ^ 2 + (finProdFinEquiv pq.2).val := by
  obtain ⟨⟨a, b⟩, ⟨c, e⟩⟩ := pq
  simp only [labelEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply, finCongr_apply,
    Fin.val_cast, finProdFinEquiv_apply_val]
  ring

theorem val_labelEquiv_mk (p q : Fin d × Fin d) :
    (labelEquiv d (p, q)).val = (finProdFinEquiv p).val * d ^ 2 + (finProdFinEquiv q).val :=
  val_labelEquiv (p, q)

theorem finProdFinEquiv_labelEquiv_symm_fst (k : Fin (d ^ 4)) :
    (finProdFinEquiv ((labelEquiv d).symm k).1).val = k.val / d ^ 2 := by
  have h := val_labelEquiv ((labelEquiv d).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h, (divMod_mul_add ((Fin.isLt _).trans_eq (sq d).symm)).1]

theorem finProdFinEquiv_labelEquiv_symm_snd (k : Fin (d ^ 4)) :
    (finProdFinEquiv ((labelEquiv d).symm k).2).val = k.val % d ^ 2 := by
  have h := val_labelEquiv ((labelEquiv d).symm k)
  rw [Equiv.apply_symm_apply] at h
  rw [h, (divMod_mul_add ((Fin.isLt _).trans_eq (sq d).symm)).2]

/-! ### The rotation map on numbers -/

/-- **The rotation map of Reingold's family on numbers.** For a base rotation `bf` and a rotation
`hf` of `H` on numbers: `rotN 0 V L = bf V L`, and at level `t + 1`, with `k = V mod d⁴`,
`w = ⌊V / d⁴⌋`, `L = i d + j`: `k' d + i' = hf (k d + i)`, `k' = p d² + q`,
`(w₁, r₁) = rotN t w p`, `(w₂, r₂) = rotN t w₁ q`, `k'' d + j' = hf ((r₂ d² + r₁) d + j)`, and the
result is `(w₂ d⁴ + k'', j' d + i')`: the zig-zag product of the relabelled square. -/
def rotN (d : ℕ) (bf : ℕ → ℕ → ℕ × ℕ) (hf : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, V, L => bf V L
  | t + 1, V, L =>
    let h₁ := hf (V % d ^ 4 * d + L / d)
    let a := rotN d bf hf t (V / d ^ 4) (h₁ / d / d ^ 2)
    let b := rotN d bf hf t a.1 (h₁ / d % d ^ 2)
    let h₂ := hf ((b.2 * d ^ 2 + a.2) * d + L % d)
    (b.1 * d ^ 4 + h₂ / d, h₂ % d * d + h₁ % d)

variable {bf : ℕ → ℕ → ℕ × ℕ} {hf : ℕ → ℕ}

/-- **Bounds of the rotation map on numbers.** -/
theorem rotN_lt (hd : 0 < d) (hbf : ∀ V < N, ∀ L < d * d, (bf V L).1 < N ∧ (bf V L).2 < d * d)
    (hhf : ∀ r, hf r < d ^ 4 * d) :
    ∀ (t V L : ℕ), V < N * (d ^ 4) ^ t → L < d * d →
      (rotN d bf hf t V L).1 < N * (d ^ 4) ^ t ∧ (rotN d bf hf t V L).2 < d * d
  | 0, V, L, hV, hL => by
    rw [pow_zero, mul_one] at hV ⊢
    exact hbf V hV L hL
  | t + 1, V, L, hV, hL => by
    have hV' : V / d ^ 4 < N * (d ^ 4) ^ t :=
      (Nat.div_lt_iff_lt_mul (pow_pos hd 4)).2 (by rwa [pow_succ (d ^ 4) t, ← mul_assoc] at hV)
    have hh₁ := hhf (V % d ^ 4 * d + L / d)
    simp only [rotN]
    generalize hf (V % d ^ 4 * d + L / d) = h₁ at hh₁ ⊢
    have hk₁ : h₁ / d < d ^ 4 := (Nat.div_lt_iff_lt_mul hd).2 hh₁
    obtain ⟨ha1, -⟩ := rotN_lt hd hbf hhf t _ _ hV' (div_sq_lt hd hk₁)
    generalize rotN d bf hf t (V / d ^ 4) (h₁ / d / d ^ 2) = a at ha1 ⊢
    obtain ⟨hb1, -⟩ := rotN_lt hd hbf hhf t _ _ ha1 (mod_sq_lt hd _)
    generalize rotN d bf hf t a.1 (h₁ / d % d ^ 2) = b at hb1 ⊢
    have hh₂ := hhf ((b.2 * d ^ 2 + a.2) * d + L % d)
    generalize hf ((b.2 * d ^ 2 + a.2) * d + L % d) = h₂ at hh₂ ⊢
    refine ⟨?_, mul_add_lt_mul (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)⟩
    calc b.1 * d ^ 4 + h₂ / d < N * (d ^ 4) ^ t * d ^ 4 :=
          mul_add_lt_mul hb1 ((Nat.div_lt_iff_lt_mul hd).2 hh₂)
      _ = N * (d ^ 4) ^ (t + 1) := by ring

/-- **The rotation map on numbers computes Reingold's family.** If `bf` computes the rotation map
of `G₀` and `hf` that of `H` on numbers, then `rotN d bf hf t` computes the rotation map of
`reingoldFamily G₀ H (labelEquiv d) t` through `vtxNum` and `finProdFinEquiv`. -/
theorem rotN_spec {G₀ : RotationMap (Fin N) (Fin d × Fin d)}
    {H : RotationMap (Fin (d ^ 4)) (Fin d)}
    (hbf : ∀ v l, bf v.val (finProdFinEquiv l).val =
      ((G₀.rot (v, l)).1.val, (finProdFinEquiv (G₀.rot (v, l)).2).val))
    (hhf : ∀ k i, hf (k.val * d + i.val) = (H.rot (k, i)).1.val * d + (H.rot (k, i)).2.val)
    (t : ℕ) (v : ReingoldVertex (Fin N) (Fin (d ^ 4)) t) (l : Fin d × Fin d) :
    rotN d bf hf t (vtxNum t v) (finProdFinEquiv l).val =
      (vtxNum t ((reingoldFamily G₀ H (labelEquiv d) t).rot (v, l)).1,
        (finProdFinEquiv ((reingoldFamily G₀ H (labelEquiv d) t).rot (v, l)).2).val) := by
  induction t generalizing l with
  | zero => exact hbf v l
  | succ t ih =>
    obtain ⟨w, k⟩ := v
    obtain ⟨i, j⟩ := l
    simp only [finProdFinEquiv_val]
    change rotN d bf hf (t + 1) (vtxNum t w * d ^ 4 + k.val) (i.val * d + j.val) = _
    simp only [rotN, mul_add_val_div, mul_add_val_mod, hhf, ← finProdFinEquiv_labelEquiv_symm_fst,
      ← finProdFinEquiv_labelEquiv_symm_snd, ih, ← val_labelEquiv_mk]
    rfl

/-! ### The stack machine -/

/-- **State of the rotation machine.** A mode (`0`: call, otherwise return), a level, the number
of a vertex of that level, the number of a label and a stack of frames in base `2 d⁴`. -/
structure RotState where
  /-- `0` for a call, anything else for a return. -/
  mode : ℕ
  /-- The level of the current graph. -/
  lvl : ℕ
  /-- The number of the current vertex. -/
  vtx : ℕ
  /-- The number of the current label. -/
  lab : ℕ
  /-- The pending frames, in base `2 d⁴`. -/
  stk : ℕ

/-- **A base call.** A call at level `0`: one base rotation, then return. -/
def RotState.callBase (bf : ℕ → ℕ → ℕ × ℕ) (s : RotState) : RotState :=
  ⟨1, 0, (bf s.vtx s.lab).1, (bf s.vtx s.lab).2, s.stk⟩

/-- **A recursive call.** A call at level `u + 1`: the first step in `H`, a frame `(0, i', j, q)`
pushed and a call at level `u` with the label `p`. -/
def RotState.callRec (d : ℕ) (hf : ℕ → ℕ) (s : RotState) : RotState :=
  ⟨0, s.lvl - 1, s.vtx / d ^ 4, hf (s.vtx % d ^ 4 * d + s.lab / d) / d / d ^ 2,
    s.stk * (2 * d ^ 4) + 2 * (hf (s.vtx % d ^ 4 * d + s.lab / d) / d % d ^ 2 +
      d ^ 2 * (s.lab % d + d * (hf (s.vtx % d ^ 4 * d + s.lab / d) % d)))⟩

/-- **A return to a first-phase frame.** A return below the top to a frame `(0, i', j, q)`: the
frame becomes `(1, i', j, r₁)` and the machine calls the same level with the label `q`. -/
def RotState.retPush (d : ℕ) (s : RotState) : RotState :=
  ⟨0, s.lvl, s.vtx, s.stk % (2 * d ^ 4) / 2 % d ^ 2,
    s.stk / (2 * d ^ 4) * (2 * d ^ 4) +
      (1 + 2 * (s.lab + d ^ 2 * (s.stk % (2 * d ^ 4) / 2 / d ^ 2)))⟩

/-- **A return to a second-phase frame.** A return below the top to a frame `(1, i', j, r₁)`: the
frame is popped, the second step in `H` is taken and the machine returns at the level above. -/
def RotState.retPop (d : ℕ) (hf : ℕ → ℕ) (s : RotState) : RotState :=
  ⟨1, s.lvl + 1,
    s.vtx * d ^ 4 + hf ((s.lab * d ^ 2 + s.stk % (2 * d ^ 4) / 2 % d ^ 2) * d +
      s.stk % (2 * d ^ 4) / 2 / d ^ 2 % d) / d,
    hf ((s.lab * d ^ 2 + s.stk % (2 * d ^ 4) / 2 % d ^ 2) * d +
      s.stk % (2 * d ^ 4) / 2 / d ^ 2 % d) % d * d + s.stk % (2 * d ^ 4) / 2 / d ^ 2 / d,
    s.stk / (2 * d ^ 4)⟩

/-- **One step of the rotation machine** with top level `top`: `callBase` or `callRec` in call
mode at level `0` or above, `retPush` or `retPop` (by the phase bit of the top frame) in return
mode below the top, and no change in return mode at the top. -/
def rotStep (d top : ℕ) (bf : ℕ → ℕ → ℕ × ℕ) (hf : ℕ → ℕ) (s : RotState) : RotState :=
  if s.mode = 0 then (if s.lvl = 0 then s.callBase bf else s.callRec d hf)
  else if s.lvl < top then
    (if s.stk % (2 * d ^ 4) % 2 = 0 then s.retPush d else s.retPop d hf)
  else s

variable {top u V L S : ℕ}

theorem rotStep_callBase : rotStep d top bf hf ⟨0, 0, V, L, S⟩ =
    ⟨1, 0, (bf V L).1, (bf V L).2, S⟩ := by
  simp [rotStep, RotState.callBase]

theorem rotStep_callRec :
    rotStep d top bf hf ⟨0, u + 1, V, L, S⟩ = RotState.callRec d hf ⟨0, u + 1, V, L, S⟩ := by
  simp [rotStep]

theorem rotStep_retPush (h : u < top) (hp : S % (2 * d ^ 4) % 2 = 0) :
    rotStep d top bf hf ⟨1, u, V, L, S⟩ = RotState.retPush d ⟨1, u, V, L, S⟩ := by
  simp only [rotStep, h, hp, Nat.one_ne_zero, ↓reduceIte]

theorem rotStep_retPop (h : u < top) (hp : ¬ S % (2 * d ^ 4) % 2 = 0) :
    rotStep d top bf hf ⟨1, u, V, L, S⟩ = RotState.retPop d hf ⟨1, u, V, L, S⟩ := by
  simp only [rotStep, h, hp, Nat.one_ne_zero, ↓reduceIte]

theorem rotStep_top : rotStep d top bf hf ⟨1, top, V, L, S⟩ = ⟨1, top, V, L, S⟩ := by
  simp [rotStep]

/-- **Running time of a call.** `rotSteps 0 = 1`, `rotSteps (u + 1) = 2 rotSteps u + 3`. -/
def rotSteps : ℕ → ℕ
  | 0 => 1
  | u + 1 => 2 * rotSteps u + 3

theorem rotSteps_add_three (u : ℕ) : rotSteps u + 3 = 2 ^ (u + 2) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    change 2 * rotSteps u + 3 + 3 = 2 ^ (u + 2 + 1)
    rw [pow_succ 2 (u + 2), ← ih]; ring

/-- **A call returns with the value of `rotN`.** Let `0 < d` and let `bf` and `hf` stay in range.
From a call at level `u ≤ top` with a vertex below `N (d⁴)^u` and a label below `d²`, after
`rotSteps u` steps the machine returns at level `u` with `rotN d bf hf u V L`, the stack
unchanged. -/
theorem rotStep_iterate_call (hd : 0 < d)
    (hbf : ∀ V < N, ∀ L < d * d, (bf V L).1 < N ∧ (bf V L).2 < d * d)
    (hhf : ∀ r, hf r < d ^ 4 * d) :
    ∀ u ≤ top, ∀ V L S, V < N * (d ^ 4) ^ u → L < d * d →
      (rotStep d top bf hf)^[rotSteps u] ⟨0, u, V, L, S⟩ =
        ⟨1, u, (rotN d bf hf u V L).1, (rotN d bf hf u V L).2, S⟩ := by
  intro u
  induction u with
  | zero =>
    intro _ V L S _ _
    change rotStep d top bf hf ⟨0, 0, V, L, S⟩ = _
    exact rotStep_callBase
  | succ u ih =>
    intro hu V L S hV hL
    have hd2 : 0 < d ^ 2 := pow_pos hd 2
    have hut : u < top := by omega
    have hV' : V / d ^ 4 < N * (d ^ 4) ^ u :=
      (Nat.div_lt_iff_lt_mul (pow_pos hd 4)).2 (by rwa [pow_succ (d ^ 4) u, ← mul_assoc] at hV)
    have key : ∀ x, (rotStep d top bf hf)^[rotSteps (u + 1)] x =
        rotStep d top bf hf ((rotStep d top bf hf)^[rotSteps u]
          (rotStep d top bf hf ((rotStep d top bf hf)^[rotSteps u] (rotStep d top bf hf x)))) := by
      intro x
      rw [show rotSteps (u + 1) = 1 + rotSteps u + 1 + rotSteps u + 1 by
        change 2 * rotSteps u + 3 = _; ring]
      rw [Function.iterate_add_apply _ (1 + rotSteps u + 1 + rotSteps u) 1,
        Function.iterate_add_apply _ (1 + rotSteps u + 1) (rotSteps u),
        Function.iterate_add_apply _ (1 + rotSteps u) 1,
        Function.iterate_add_apply _ 1 (rotSteps u), Function.iterate_one]
    rw [key, rotStep_callRec]
    simp only [RotState.callRec, rotN, Nat.add_sub_cancel]
    have hh₁ := hhf (V % d ^ 4 * d + L / d)
    generalize hf (V % d ^ 4 * d + L / d) = h₁ at hh₁ ⊢
    have hk₁ : h₁ / d < d ^ 4 := (Nat.div_lt_iff_lt_mul hd).2 hh₁
    have hp := div_sq_lt hd hk₁
    rw [ih hut.le _ _ _ hV' hp]
    obtain ⟨ha1, ha2⟩ := rotN_lt hd hbf hhf u _ _ hV' hp
    generalize rotN d bf hf u (V / d ^ 4) (h₁ / d / d ^ 2) = a at ha1 ha2 ⊢
    have hi₁ : h₁ % d < d := Nat.mod_lt _ hd
    have hj₀ : L % d < d := Nat.mod_lt _ hd
    have hq : h₁ / d % d ^ 2 < d ^ 2 := Nat.mod_lt _ hd2
    have hij : L % d + d * (h₁ % d) < d ^ 2 := add_mul_lt_sq hj₀ hi₁
    have hX0 := add_mul_lt_pow_four hq hij
    have e0 := divMod_mul_add (a := S)
      (show 2 * (h₁ / d % d ^ 2 + d ^ 2 * (L % d + d * (h₁ % d))) < 2 * d ^ 4 by omega)
    rw [rotStep_retPush hut (by rw [e0.2]; exact Nat.mul_mod_right 2 _)]
    simp only [RotState.retPush, e0.1, e0.2, Nat.mul_div_cancel_left _ Nat.zero_lt_two,
      (divMod_add_mul hq).1, (divMod_add_mul hq).2]
    rw [ih hut.le _ _ _ ha1 (hq.trans_eq (sq d))]
    obtain ⟨hb1, hb2⟩ := rotN_lt hd hbf hhf u _ _ ha1 (hq.trans_eq (sq d))
    generalize rotN d bf hf u a.1 (h₁ / d % d ^ 2) = b at hb1 hb2 ⊢
    have ha2' : a.2 < d ^ 2 := ha2.trans_eq (sq d).symm
    have hX1 := add_mul_lt_pow_four ha2' hij
    have e1 := divMod_mul_add (a := S)
      (show 1 + 2 * (a.2 + d ^ 2 * (L % d + d * (h₁ % d))) < 2 * d ^ 4 by omega)
    have o1 := divMod_add_mul (a := a.2 + d ^ 2 * (L % d + d * (h₁ % d)))
      (show 1 < 2 by norm_num)
    rw [rotStep_retPop hut (by rw [e1.2, o1.2]; norm_num)]
    simp only [RotState.retPop, e1.1, e1.2, o1.1, (divMod_add_mul ha2').1,
      (divMod_add_mul ha2').2, (divMod_add_mul hj₀).1, (divMod_add_mul hj₀).2]

/-! ### Bounds on the states -/

/-- **Bounds on the states of the rotation machine** with top level `top`: mode at most `1`,
level at most `top`, vertex below `N (d⁴)^level`, label below `d²`, stack below
`(2 d⁴)^(top - level)`. -/
def RotInv (d N top : ℕ) (s : RotState) : Prop :=
  s.mode ≤ 1 ∧ s.lvl ≤ top ∧ s.vtx < N * (d ^ 4) ^ s.lvl ∧ s.lab < d * d ∧
    s.stk < (2 * d ^ 4) ^ (top - s.lvl)

/-- **The rotation machine preserves `RotInv`**, if `0 < d` and `bf` and `hf` stay in range. -/
theorem rotInv_rotStep (hd : 0 < d)
    (hbf : ∀ V < N, ∀ L < d * d, (bf V L).1 < N ∧ (bf V L).2 < d * d)
    (hhf : ∀ r, hf r < d ^ 4 * d) {s : RotState} (h : RotInv d N top s) :
    RotInv d N top (rotStep d top bf hf s) := by
  obtain ⟨m, l, V, L, S⟩ := s
  obtain ⟨hm, hl, hV, hL, hS⟩ := h
  dsimp only at hm hl hV hL hS
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hF : 0 < 2 * d ^ 4 := by have := pow_pos hd 4; omega
  unfold rotStep
  dsimp only
  split_ifs with h1 h2 h3 h4
  · subst h1 h2
    rw [pow_zero, mul_one] at hV
    obtain ⟨hb1, hb2⟩ := hbf V hV L hL
    simp only [RotInv, RotState.callBase]
    refine ⟨by simp, by simp, by simpa using hb1, hb2, by simpa using hS⟩
  · obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hh₁ := hhf (V % d ^ 4 * d + L / d)
    simp only [RotInv, RotState.callRec, Nat.add_sub_cancel]
    generalize hf (V % d ^ 4 * d + L / d) = h₁ at hh₁ ⊢
    have hk₁ : h₁ / d < d ^ 4 := (Nat.div_lt_iff_lt_mul hd).2 hh₁
    have hij : L % d + d * (h₁ % d) < d ^ 2 := add_mul_lt_sq (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
    have hX0 := add_mul_lt_pow_four (Nat.mod_lt (h₁ / d) hd2) hij
    refine ⟨by simp, by omega, ?_, div_sq_lt hd hk₁, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul (pow_pos hd 4)).2
        (by rwa [pow_succ (d ^ 4) l, ← mul_assoc] at hV)
    · have e : top - l = top - (l + 1) + 1 := by omega
      rw [e, pow_succ (2 * d ^ 4) (top - (l + 1))]
      exact mul_add_lt_mul hS (by omega)
  · have hfr : S % (2 * d ^ 4) / 2 < d ^ 4 := by
      have := Nat.mod_lt S hF; omega
    have hij : S % (2 * d ^ 4) / 2 / d ^ 2 < d ^ 2 :=
      (Nat.div_lt_iff_lt_mul hd2).2 (hfr.trans_eq (by ring))
    have hX := add_mul_lt_pow_four (hL.trans_eq (sq d).symm) hij
    have hS' : S / (2 * d ^ 4) < (2 * d ^ 4) ^ (top - l - 1) := by
      rw [Nat.div_lt_iff_lt_mul hF, ← pow_succ, show top - l - 1 + 1 = top - l by omega]
      exact hS
    simp only [RotInv, RotState.retPush]
    refine ⟨by simp, hl, hV, mod_sq_lt hd _, ?_⟩
    calc S / (2 * d ^ 4) * (2 * d ^ 4) + (1 + 2 * (L + d ^ 2 * (S % (2 * d ^ 4) / 2 / d ^ 2)))
        < (2 * d ^ 4) ^ (top - l - 1) * (2 * d ^ 4) := mul_add_lt_mul hS' (by omega)
      _ = (2 * d ^ 4) ^ (top - l) := by
        rw [← pow_succ, show top - l - 1 + 1 = top - l by omega]
  · have hfr : S % (2 * d ^ 4) / 2 < d ^ 4 := by
      have := Nat.mod_lt S hF; omega
    have hij : S % (2 * d ^ 4) / 2 / d ^ 2 < d * d := div_sq_lt hd hfr
    have hS' : S / (2 * d ^ 4) < (2 * d ^ 4) ^ (top - (l + 1)) := by
      rw [Nat.div_lt_iff_lt_mul hF, ← pow_succ, show top - (l + 1) + 1 = top - l by omega]
      exact hS
    have hh₂ := hhf ((L * d ^ 2 + S % (2 * d ^ 4) / 2 % d ^ 2) * d +
      S % (2 * d ^ 4) / 2 / d ^ 2 % d)
    simp only [RotInv, RotState.retPop]
    generalize hf ((L * d ^ 2 + S % (2 * d ^ 4) / 2 % d ^ 2) * d +
      S % (2 * d ^ 4) / 2 / d ^ 2 % d) = h₂ at hh₂ ⊢
    refine ⟨by simp, by omega, ?_, ?_, hS'⟩
    · calc V * d ^ 4 + h₂ / d < N * (d ^ 4) ^ l * d ^ 4 :=
            mul_add_lt_mul hV ((Nat.div_lt_iff_lt_mul hd).2 hh₂)
        _ = N * (d ^ 4) ^ (l + 1) := by ring
    · exact mul_add_lt_mul (Nat.mod_lt _ hd) (Nat.div_lt_of_lt_mul hij)
  · simp only [RotInv]
    exact ⟨hm, hl, hV, hL, hS⟩

/-- **The runs of the rotation machine stay within `RotInv`**, if `0 < d` and `bf` and `hf` stay in
range. -/
theorem rotInv_iterate (hd : 0 < d)
    (hbf : ∀ V < N, ∀ L < d * d, (bf V L).1 < N ∧ (bf V L).2 < d * d)
    (hhf : ∀ r, hf r < d ^ 4 * d) {s : RotState} (h : RotInv d N top s) (n : ℕ) :
    RotInv d N top ((rotStep d top bf hf)^[n] s) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact rotInv_rotStep hd hbf hhf ih

end Cslib.Complexity.USTCON.Program
