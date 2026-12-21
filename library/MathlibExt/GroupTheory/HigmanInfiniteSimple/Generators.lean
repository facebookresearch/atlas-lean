/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Cantor
public import MathlibExt.GroupTheory.HigmanInfiniteSimple.Words

/-!
# The generators of Thompson's group `V` and their base relations

`ThompsonV.swapCones a b` exchanges the cones of two prefix-incomparable words `a` and `b`,
replacing the prefix `a` by `b` and vice versa. The generators of the model are
`x₀` (`ThompsonV.x0`, mapping the cones `00, 01, 1` to `0, 10, 11`), `t₀ = swapCones 0 10` and
`u₀ = swapCones 0 1`, together with their images `x₁, t₁, u₁` under `iota [1]`.
`ThompsonV.modelGens_baseRels` checks the thirty-four base relations of `ThompsonV.Gens.basePairs`.
-/

@[expose] public section

namespace ThompsonV

open Cantor

/-! ### Cone swaps -/

/- Neither word is a prefix of the other, so their cones are disjoint. -/
def Incomp (a b : List Bool) : Prop := ¬ a <+: b ∧ ¬ b <+: a

theorem Incomp.symm {a b : List Bool} (h : Incomp a b) : Incomp b a := ⟨h.2, h.1⟩

/- Two words that are both prefixes of the same sequence are comparable. -/
theorem prefix_or_prefix_of_take {a b : List Bool} {p : Cantor} (ha : take a.length p = a)
    (hb : take b.length p = b) : a <+: b ∨ b <+: a := by
  rcases le_total a.length b.length with h | h
  · left
    obtain ⟨q, hq⟩ := (mem_cone_iff b p).mpr hb
    rw [hq, take_pre_of_le h] at ha
    rw [← ha]
    exact List.take_prefix _ _
  · right
    obtain ⟨q, hq⟩ := (mem_cone_iff a p).mpr ha
    rw [hq, take_pre_of_le h] at hb
    rw [← hb]
    exact List.take_prefix _ _

/- The map exchanging the prefixes `a` and `b`. -/
def swapFun (a b : List Bool) (p : Cantor) : Cantor :=
  if take a.length p = a then pre b (drop a.length p)
  else if take b.length p = b then pre a (drop b.length p) else p

theorem swapFun_pre_left {a b : List Bool} (q : Cantor) : swapFun a b (pre a q) = pre b q := by
  simp [swapFun]

theorem swapFun_pre_right {a b : List Bool} (h : Incomp a b) (q : Cantor) :
    swapFun a b (pre b q) = pre a q := by
  have : take a.length (pre b q) ≠ a := by
    intro ha
    rcases prefix_or_prefix_of_take ha (take_pre b q) with h' | h'
    · exact h.1 h'
    · exact h.2 h'
  simp [swapFun, this]

theorem swapFun_of_ne {a b : List Bool} {p : Cantor} (ha : take a.length p ≠ a)
    (hb : take b.length p ≠ b) : swapFun a b p = p := by
  simp [swapFun, ha, hb]

theorem swapFun_involutive {a b : List Bool} (h : Incomp a b) :
    Function.Involutive (swapFun a b) := by
  intro p
  by_cases ha : take a.length p = a
  · obtain ⟨q, rfl⟩ := (mem_cone_iff a p).mpr ha
    rw [swapFun_pre_left, swapFun_pre_right h]
  · by_cases hb : take b.length p = b
    · obtain ⟨q, rfl⟩ := (mem_cone_iff b p).mpr hb
      rw [swapFun_pre_right h, swapFun_pre_left]
    · rw [swapFun_of_ne ha hb, swapFun_of_ne ha hb]

open Classical in
/-- **Swapping two cones of Cantor space.** For finite binary words $a$ and $b$ neither of which is
a prefix of the other, the permutation of the Cantor space $\{0,1\}^{\mathbb N}$ of infinite binary
sequences (with $0$ for false and $1$ for true) that maps $aq$ to $bq$ and $bq$ to $aq$ for every
sequence $q$, and fixes every sequence beginning with neither $a$ nor $b$; here $wq$ is the word $w$
followed by the sequence $q$. When one of $a$ and $b$ is a prefix of the other, it is the identity
permutation.

Source: derived here. -/
noncomputable def swapCones (a b : List Bool) : Equiv.Perm Cantor :=
  if h : Incomp a b then (swapFun_involutive h).toPerm _ else 1

theorem swapCones_apply {a b : List Bool} (h : Incomp a b) (p : Cantor) :
    swapCones a b p = swapFun a b p := by
  simp [swapCones, h]

theorem swapCones_pre_left {a b : List Bool} (h : Incomp a b) (q : Cantor) :
    swapCones a b (pre a q) = pre b q := by
  rw [swapCones_apply h, swapFun_pre_left]

theorem swapCones_pre_right {a b : List Bool} (h : Incomp a b) (q : Cantor) :
    swapCones a b (pre b q) = pre a q := by
  rw [swapCones_apply h, swapFun_pre_right h]

theorem swapCones_of_ne {a b : List Bool} {p : Cantor} (ha : take a.length p ≠ a)
    (hb : take b.length p ≠ b) : swapCones a b p = p := by
  by_cases h : Incomp a b
  · rw [swapCones_apply h, swapFun_of_ne ha hb]
  · simp [swapCones, h]

theorem swapCones_mul_self (a b : List Bool) : swapCones a b * swapCones a b = 1 := by
  by_cases h : Incomp a b
  · ext p : 1
    simp [swapCones_apply h, swapFun_involutive h p]
  · simp [swapCones, h]

theorem swapCones_mem (a b : List Bool) : swapCones a b ∈ V := by
  by_cases h : Incomp a b
  · refine ⟨max a.length b.length, fun z hz => ?_⟩
    by_cases hza : z.take a.length = a
    · refine ⟨b ++ z.drop a.length, fun q => ?_⟩
      have e : z = a ++ z.drop a.length := by
        conv_lhs => rw [← List.take_append_drop a.length z]
        rw [hza]
      conv_lhs => rw [e, pre_append]
      rw [swapCones_pre_left h, pre_append]
    · by_cases hzb : z.take b.length = b
      · refine ⟨a ++ z.drop b.length, fun q => ?_⟩
        have e : z = b ++ z.drop b.length := by
          conv_lhs => rw [← List.take_append_drop b.length z]
          rw [hzb]
        conv_lhs => rw [e, pre_append]
        rw [swapCones_pre_right h, pre_append]
      · refine ⟨z, fun q => swapCones_of_ne ?_ ?_⟩
        · rwa [take_pre_of_le (by omega)]
        · rwa [take_pre_of_le (by omega)]
  · simp only [swapCones, h, dite_false]
    exact V.one_mem

theorem Incomp.append {a b : List Bool} (h : Incomp a b) (w : List Bool) :
    Incomp (w ++ a) (w ++ b) := by
  constructor
  · intro h'
    exact h.1 ((List.prefix_append_right_inj w).mp h')
  · intro h'
    exact h.2 ((List.prefix_append_right_inj w).mp h')

theorem iota_swapCones {a b : List Bool} (h : Incomp a b) (w : List Bool) :
    iota w (swapCones a b) = swapCones (w ++ a) (w ++ b) := by
  have h' := h.append w
  ext p : 1
  by_cases hw : take w.length p = w
  · obtain ⟨q, rfl⟩ := (mem_cone_iff w p).mpr hw
    rw [iota_pre]
    by_cases ha : take a.length q = a
    · obtain ⟨r, rfl⟩ := (mem_cone_iff a q).mpr ha
      rw [swapCones_pre_left h, ← pre_append, ← pre_append, swapCones_pre_left h']
    · by_cases hb : take b.length q = b
      · obtain ⟨r, rfl⟩ := (mem_cone_iff b q).mpr hb
        rw [swapCones_pre_right h, ← pre_append, ← pre_append, swapCones_pre_right h']
      · rw [swapCones_of_ne ha hb, swapCones_of_ne]
        · rw [List.length_append, show w.length + a.length = (w ++ a).length by simp]
          intro e
          obtain ⟨r, hr⟩ := (mem_cone_iff _ _).mpr e
          rw [pre_append, pre_inj] at hr
          exact ha (by rw [hr, take_pre])
        · intro e
          obtain ⟨r, hr⟩ := (mem_cone_iff _ _).mpr e
          rw [pre_append, pre_inj] at hr
          exact hb (by rw [hr, take_pre])
  · rw [iota_of_ne hw, swapCones_of_ne]
    · intro e
      obtain ⟨r, hr⟩ := (mem_cone_iff _ _).mpr e
      exact hw (by rw [hr, pre_append, take_pre])
    · intro e
      obtain ⟨r, hr⟩ := (mem_cone_iff _ _).mpr e
      exact hw (by rw [hr, pre_append, take_pre])

/- A permutation fixing the cone of `w` pointwise commutes with every `iota w f`. -/
theorem commute_iota_of_fix {g : Equiv.Perm Cantor} {w : List Bool}
    (hg : ∀ q, g (pre w q) = pre w q) (f : Equiv.Perm Cantor) : Commute g (iota w f) := by
  ext p : 1
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hw : take w.length p = w
  · obtain ⟨q, rfl⟩ := (mem_cone_iff w p).mpr hw
    rw [iota_pre, hg, hg, iota_pre]
  · have hw' : take w.length (g p) ≠ w := by
      intro e
      obtain ⟨q, hq⟩ := (mem_cone_iff w _).mpr e
      apply hw
      have : p = pre w q := g.injective (by rw [hq, hg])
      rw [this, take_pre]
    rw [iota_of_ne hw, iota_of_ne hw']

/-! ### The generator `x₀` -/

/- `x₀` maps `00q ↦ 0q`, `01q ↦ 10q` and `1q ↦ 11q`. -/
def x0Fun (p : Cantor) : Cantor :=
  if p 0 then cons true p
  else if p 1 then cons true (cons false (tail (tail p))) else cons false (tail (tail p))

/- The inverse of `x₀`: `0q ↦ 00q`, `10q ↦ 01q` and `11q ↦ 1q`. -/
def x0InvFun (p : Cantor) : Cantor :=
  if p 0 then (if p 1 then tail p else cons false (cons true (tail (tail p))))
  else cons false p

private theorem cantor_cases (p : Cantor) : ∃ a b r, p = cons a (cons b r) :=
  ⟨p 0, p 1, tail (tail p), by
    funext n
    rcases n with _ | _ | n <;> rfl⟩

/-- **The generator $x_0$.** The permutation of the Cantor space $\{0,1\}^{\mathbb N}$ of infinite
binary sequences (with $0$ for false and $1$ for true) that maps $00q$ to $0q$, $01q$ to $10q$ and
$1q$ to $11q$ for every sequence $q$, where $wq$ is the word $w$ followed by $q$.

Source: derived here. It is the inverse of the generator $A$ of Thompson's group $F$ in [J. W.
Cannon, W. J. Floyd and W. R. Parry, *Introductory notes on Richard Thompson's groups*
(§1)](https://doi.org/10.5169/seals-87877) (not read; unverified), written on binary expansions. -/
def x0 : Equiv.Perm Cantor where
  toFun := x0Fun
  invFun := x0InvFun
  left_inv p := by
    obtain ⟨a, b, r, rfl⟩ := cantor_cases p
    cases a <;> cases b <;> rfl
  right_inv p := by
    obtain ⟨a, b, r, rfl⟩ := cantor_cases p
    cases a <;> cases b <;> rfl

@[simp] theorem x0_ff (p : Cantor) : x0 (cons false (cons false p)) = cons false p := rfl

@[simp] theorem x0_ft (p : Cantor) :
    x0 (cons false (cons true p)) = cons true (cons false p) := rfl

@[simp] theorem x0_t (p : Cantor) : x0 (cons true p) = cons true (cons true p) := rfl

@[simp] theorem x0_inv_f (p : Cantor) : x0⁻¹ (cons false p) = cons false (cons false p) := rfl

@[simp] theorem x0_inv_tf (p : Cantor) :
    x0⁻¹ (cons true (cons false p)) = cons false (cons true p) := rfl

@[simp] theorem x0_inv_tt (p : Cantor) : x0⁻¹ (cons true (cons true p)) = cons true p := rfl

theorem x0_mem : x0 ∈ V := by
  refine ⟨2, fun w hw => ?_⟩
  match w, hw with
  | [false, false], _ => exact ⟨[false], fun _ => rfl⟩
  | [false, true], _ => exact ⟨[true, false], fun _ => rfl⟩
  | [true, b], _ => exact ⟨[true, true, b], fun _ => rfl⟩

/-! ### The model generators -/

/-- **The generator $t_0$.** The permutation of the Cantor space $\{0,1\}^{\mathbb N}$ of infinite
binary sequences (with $0$ for false and $1$ for true) that exchanges $0q$ and $10q$ for every
sequence $q$ and fixes every sequence beginning with $11$, where $wq$ is the word $w$ followed by
$q$.

Source: derived here. -/
noncomputable def t0 : Equiv.Perm Cantor := swapCones [false] [true, false]

/-- **The generator $u_0$.** The permutation of the Cantor space $\{0,1\}^{\mathbb N}$ of infinite
binary sequences (with $0$ for false and $1$ for true) that exchanges $0q$ and $1q$ for every
sequence $q$, that is, that changes the first term of every sequence.

Source: derived here. -/
noncomputable def u0 : Equiv.Perm Cantor := swapCones [false] [true]

theorem incomp_t0 : Incomp [false] [true, false] := by
  constructor <;> simp [List.IsPrefix]

theorem incomp_u0 : Incomp [false] [true] := by
  constructor <;> simp [List.IsPrefix]

@[simp] theorem t0_f (p : Cantor) : t0 (cons false p) = cons true (cons false p) :=
  swapCones_pre_left incomp_t0 p

@[simp] theorem t0_tf (p : Cantor) : t0 (cons true (cons false p)) = cons false p :=
  swapCones_pre_right incomp_t0 p

@[simp] theorem t0_tt (p : Cantor) : t0 (cons true (cons true p)) = cons true (cons true p) :=
  swapCones_of_ne (by simp [take]) (by simp [take])

@[simp] theorem u0_f (p : Cantor) : u0 (cons false p) = cons true p :=
  swapCones_pre_left incomp_u0 p

@[simp] theorem u0_t (p : Cantor) : u0 (cons true p) = cons false p :=
  swapCones_pre_right incomp_u0 p

@[simp] theorem iota_t_t (f : Equiv.Perm Cantor) (p : Cantor) :
    iota [true] f (cons true p) = cons true (f p) :=
  iota_pre [true] f p

@[simp] theorem iota_t_f (f : Equiv.Perm Cantor) (p : Cantor) :
    iota [true] f (cons false p) = cons false p :=
  iota_of_ne (by simp [take]) f

theorem iota_t_inv (f : Equiv.Perm Cantor) : (iota [true] f)⁻¹ = iota [true] f⁻¹ :=
  (map_inv _ f).symm

/- The six generators of the model of Thompson's group `V`. -/
noncomputable def modelGens : Gens (Equiv.Perm Cantor) :=
  ⟨x0, iota [true] x0, t0, iota [true] t0, u0, iota [true] u0⟩

private theorem x0_rule (w : List Bool) : Rule x0 (true :: w) (true :: true :: w) :=
  fun _ => rfl

private theorem shiftSeq_eq_iota (a : Equiv.Perm Cantor) :
    ∀ n, Gens.shiftSeq a (iota [true] a) x0 n = iota (List.replicate n true) a
  | 0 => (iota_nil a).symm
  | 1 => rfl
  | n + 2 => by
    rw [Gens.shiftSeq, shiftSeq_eq_iota a (n + 1)]
    exact conj_iota (x0_rule (List.replicate n true)) a

theorem modelGens_x (n : ℕ) : modelGens.x n = iota (List.replicate n true) x0 :=
  shiftSeq_eq_iota x0 n

theorem modelGens_t (n : ℕ) : modelGens.t n = iota (List.replicate n true) t0 :=
  shiftSeq_eq_iota t0 n

theorem modelGens_u (n : ℕ) : modelGens.u n = iota (List.replicate n true) u0 :=
  shiftSeq_eq_iota u0 n

theorem iota_replicate_succ (n : ℕ) (a : Equiv.Perm Cantor) :
    iota (List.replicate (n + 1) true) a = iota [true] (iota (List.replicate n true) a) := by
  rw [List.replicate_succ, ← List.singleton_append, iota_append]

theorem modelGens_x_succ (n : ℕ) : modelGens.x (n + 1) = iota [true] (modelGens.x n) := by
  rw [modelGens_x, modelGens_x, iota_replicate_succ]

theorem modelGens_t_succ (n : ℕ) : modelGens.t (n + 1) = iota [true] (modelGens.t n) := by
  rw [modelGens_t, modelGens_t, iota_replicate_succ]

theorem modelGens_u_succ (n : ℕ) : modelGens.u (n + 1) = iota [true] (modelGens.u n) := by
  rw [modelGens_u, modelGens_u, iota_replicate_succ]

/-! ### The base relations in the model -/

/- Evaluate products of the generators on an explicit prefix. -/
local macro "gen_eval" : tactic => `(tactic| simp only [Equiv.Perm.mul_apply,
  Equiv.Perm.one_apply, pow_three, x0_ff, x0_ft, x0_t, x0_inv_f, x0_inv_tf, x0_inv_tt, t0_f, t0_tf,
  t0_tt, u0_f, u0_t, iota_t_t, iota_t_f, iota_t_inv])

private theorem perm_ext5 {f g : Equiv.Perm Cantor}
    (h : ∀ a b c d e r, f (cons a (cons b (cons c (cons d (cons e r))))) =
      g (cons a (cons b (cons c (cons d (cons e r)))))) : f = g := by
  ext p : 1
  have hp : p = cons (p 0) (cons (p 1) (cons (p 2) (cons (p 3) (cons (p 4)
      (fun n => p (n + 5)))))) := by
    funext n
    rcases n with _ | _ | _ | _ | _ | n <;> rfl
  rw [hp]
  exact h _ _ _ _ _ _

private theorem rel_t0t1 : (t0 * iota [true] t0) ^ 3 = 1 := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> gen_eval

private theorem rel_t0u1 : (t0 * iota [true] u0) ^ 3 = 1 := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> gen_eval

private theorem rel_N4 : (iota [true] x0)⁻¹ * t0 * iota [true] t0 = t0 * x0⁻¹ := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> cases d <;> gen_eval

private theorem rel_N5 : t0 * iota [true] u0 = u0 * x0⁻¹ := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> gen_eval

private theorem rel_N6 : x0⁻¹ * iota [true] t0 * t0 = t0 * (iota [true] x0)⁻¹ := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> cases d <;> gen_eval

private theorem rel_N7 : x0⁻¹ * iota [true] u0 * t0 = u0 := by
  refine perm_ext5 fun a b c d e r => ?_
  cases a <;> cases b <;> cases c <;> gen_eval

private theorem b_fix (q : Cantor) :
    (x0⁻¹ * iota [true] x0) (pre [true, true] q) = pre [true, true] q := by
  simp only [pre_cons, pre_nil, Equiv.Perm.mul_apply, iota_t_t, x0_t, x0_inv_tt]

private theorem t0_fix (q : Cantor) : t0 (pre [true, true] q) = pre [true, true] q := by
  simp only [pre_cons, pre_nil, t0_tt]

private theorem iota_rep_add_two (n : ℕ) (a : Equiv.Perm Cantor) :
    iota (List.replicate (n + 2) true) a = iota [true, true] (iota (List.replicate n true) a) := by
  rw [show List.replicate (n + 2) true = [true, true] ++ List.replicate n true by
    simp [List.replicate_succ], iota_append]

private theorem x_add_two (n : ℕ) :
    modelGens.x (n + 2) = iota [true, true] (iota (List.replicate n true) x0) := by
  rw [modelGens_x, iota_rep_add_two]

private theorem t_add_two (n : ℕ) :
    modelGens.t (n + 2) = iota [true, true] (iota (List.replicate n true) t0) := by
  rw [modelGens_t, iota_rep_add_two]

private theorem u_add_two (n : ℕ) :
    modelGens.u (n + 2) = iota [true, true] (iota (List.replicate n true) u0) := by
  rw [modelGens_u, iota_rep_add_two]

private theorem x_one : modelGens.x 1 = iota [true] x0 := rfl
private theorem t_one : modelGens.t 1 = iota [true] t0 := rfl
private theorem u_one : modelGens.u 1 = iota [true] u0 := rfl
private theorem x_zero : modelGens.x 0 = x0 := rfl
private theorem t_zero : modelGens.t 0 = t0 := rfl
private theorem u_zero : modelGens.u 0 = u0 := rfl

/- **The model generators satisfy the base relations.** The six generators
`x₀, x₁, t₀, t₁, u₀, u₁` of the model of Thompson's group `V` satisfy the thirty-four base
relations listed in `ThompsonV.Gens.basePairs`. This verification is given here. -/
theorem modelGens_baseRels : modelGens.BaseRels := by
  have cb := fun n => commute_iota_of_fix b_fix (iota (List.replicate n true) x0)
  have cbt := fun n => commute_iota_of_fix b_fix (iota (List.replicate n true) t0)
  have cbu := fun n => commute_iota_of_fix b_fix (iota (List.replicate n true) u0)
  have ctx := fun n => commute_iota_of_fix t0_fix (iota (List.replicate n true) x0)
  have ctt := fun n => commute_iota_of_fix t0_fix (iota (List.replicate n true) t0)
  have ctu := fun n => commute_iota_of_fix t0_fix (iota (List.replicate n true) u0)
  have hx := fun n => modelGens_x_succ n
  have ht := fun n => modelGens_t_succ n
  have hu := fun n => modelGens_u_succ n
  have sqt : t0 ^ 2 = 1 := by rw [sq, t0, swapCones_mul_self]
  have squ : u0 ^ 2 = 1 := by rw [sq, u0, swapCones_mul_self]
  simp only [Gens.BaseRels, Gens.basePairs, List.forall_mem_cons]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- `b` commutes with `x 2` and `x 3`
  · exact (x_add_two 0 ▸ cb 0).eq
  · exact (x_add_two 1 ▸ cb 1).eq
  -- involutions
  · exact sqt
  · rw [t_one, ← map_pow, sqt, map_one]
  · exact squ
  · rw [u_one, ← map_pow, squ, map_one]
  -- braid relations
  · exact rel_t0t1
  · rw [ht 1, t_one, ← map_mul, ← map_pow, rel_t0t1, map_one]
  · exact rel_t0u1
  · rw [hu 1, t_one, u_one, ← map_mul, ← map_pow, rel_t0u1, map_one]
  -- `b` commutes with `t 2, t 3, u 2, u 3`
  · exact (t_add_two 0 ▸ cbt 0).eq
  · exact (t_add_two 1 ▸ cbt 1).eq
  · exact (u_add_two 0 ▸ cbu 0).eq
  · exact (u_add_two 1 ▸ cbu 1).eq
  -- `t 0` commutes with `x 2, x 3`, and `t 1` with `x 3, x 4`
  · exact (x_add_two 0 ▸ ctx 0).eq.symm
  · exact (x_add_two 1 ▸ ctx 1).eq.symm
  · rw [hx 2, t_one, ← map_mul, ← map_mul, x_add_two 0, (ctx 0).eq]
  · rw [hx 3, t_one, ← map_mul, ← map_mul, x_add_two 1, (ctx 1).eq]
  -- `t 0` commutes with `t 2, t 3`, and `t 1` with `t 3, t 4`
  · exact (t_add_two 0 ▸ ctt 0).eq
  · exact (t_add_two 1 ▸ ctt 1).eq
  · rw [ht 2, t_one, ← map_mul, ← map_mul, t_add_two 0, (ctt 0).eq]
  · rw [ht 3, t_one, ← map_mul, ← map_mul, t_add_two 1, (ctt 1).eq]
  -- `t 0` commutes with `u 2, u 3`, and `t 1` with `u 3, u 4`
  · exact (u_add_two 0 ▸ ctu 0).eq
  · exact (u_add_two 1 ▸ ctu 1).eq
  · rw [hu 2, t_one, ← map_mul, ← map_mul, u_add_two 0, (ctu 0).eq]
  · rw [hu 3, t_one, ← map_mul, ← map_mul, u_add_two 1, (ctu 1).eq]
  -- the relations `N4`–`N7` at `m = 0, 1`
  · exact rel_N4
  · rw [hx 1, ht 1, x_one, t_one, ← map_inv, ← map_mul, ← map_mul, rel_N4, map_mul, map_inv]
  · exact rel_N5
  · rw [hu 1, x_one, t_one, u_one, ← map_mul, rel_N5, map_mul, map_inv]
  · exact rel_N6
  · rw [hx 1, ht 1, x_one, t_one, ← map_inv, ← map_mul, ← map_mul, ← map_inv, ← map_mul,
      rel_N6]
  · exact rel_N7
  · refine ⟨?_, by simp⟩
    rw [hu 1, x_one, t_one, u_one, ← map_inv, ← map_mul, ← map_mul, rel_N7]

end ThompsonV
