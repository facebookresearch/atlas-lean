/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.RepeatingValues
public import Mathlib.Computability.RE
public import Mathlib.Logic.Equiv.Nat
import CSLibExt.Computability.Decidability.PrimrecList
import Mathlib
import MathlibExt.Computability.RE

/-!
# Single-sided games of the logic of repeating values with past obligations are decidable

`Cslib.Logic.RepeatingValuesWanted.single_sided_lrv_past_decidable` shows that the set of codes of
winning formulas of single-sided `LRV[⊤, ←]` games is computable, over every infinite data domain.

On each valid input the winning player has a finite certificate, and the certificates for each
player form a recursively enumerable set. The type of a datum records which variables carried
it in the current window and
whether they carried it earlier; a round acts on the numbers of data of each type, so the game is
a one-sided counter game. A certificate is a finite graph of moves with counts for the types,
where some counts are unbounded for the environment, together with lexicographic ranks on the
product with the tableau of the formula (for the system, of its negation). Ranks along a play
contradict the eventualities of the tableau and the actual counts, which gives soundness.
For completeness the tableau is determinised into an automaton with Streett acceptance (`Str` on
the deterministic run induced by `w`: infinitely many bad visits at priority `j` imply infinitely
many visits below
`j`, equivalent to the tableau via `exists_aut`), whose budgets become further counters.
Minimal winning positions give the certificate of the system. When the system
does not win, positions truncated at a bound give the certificate of the environment; its
ranks come from Farkas' lemma and closed walks in finite weighted graphs.

## Main definitions

* `Cslib.Logic.RepeatingValuesWanted.GameFormula`: formulas over countable variable names.
* `Cslib.Logic.RepeatingValuesWanted.codeFormula`: Gödel numbering of these formulas.
* `Cslib.Logic.RepeatingValuesWanted.pastFragment`: the fragment `LRV[⊤, ←]`.
* `Cslib.Logic.RepeatingValuesWanted.environmentBooleansOnly`: no system Boolean variable occurs.

## Main results

* `Cslib.Logic.RepeatingValuesWanted.single_sided_lrv_past_decidable`: decidability of the
  existence of winning strategies.

Source: D. Figueira, A. Majumdar and M. Praveen, "Playing with Repetitions in Data Words Using
Energy Games", Logical Methods in Computer Science 16(3):1 (2020); arXiv:1802.07435v7, §§2–3 and 5
(not read; unverified).
-/

@[expose] public section

namespace Cslib.Logic.RepeatingValuesWanted

open Cslib.Logic.LRV

/-- Countable variable names, with environment names on the left and system names on the right. -/
abbrev GameFormula := Formula (ℕ ⊕ ℕ) (ℕ ⊕ ℕ)

/-- Gödel numbering of LRV formulas by distinct constructor tags and natural-number pairing.
Variable ownership, signed offsets, obligation direction, comparison and guards are encoded;
variables are coded by `Equiv.natSumNatEquivNat` and signed offsets by `Equiv.intEquivNat`. -/
def codeFormula : GameFormula → ℕ
  | .atom q => Nat.pair 0 (Equiv.natSumNatEquivNat q)
  | .top => Nat.pair 1 0
  | .offsetEq x j y =>
      Nat.pair 2 (Nat.pair (Equiv.natSumNatEquivNat x)
        (Nat.pair (Equiv.intEquivNat j) (Equiv.natSumNatEquivNat y)))
  | .obligation d c x p y =>
      Nat.pair 3 (Nat.pair (if d = .past then 1 else 0)
        (Nat.pair (if c = .different then 1 else 0)
          (Nat.pair (Equiv.natSumNatEquivNat x)
            (Nat.pair (codeFormula p) (Equiv.natSumNatEquivNat y)))))
  | .neg p => Nat.pair 4 (codeFormula p)
  | .conj p q => Nat.pair 5 (Nat.pair (codeFormula p) (codeFormula q))
  | .next p => Nat.pair 6 (codeFormula p)
  | .prev p => Nat.pair 7 (codeFormula p)
  | .until p q => Nat.pair 8 (Nat.pair (codeFormula p) (codeFormula q))
  | .since p q => Nat.pair 9 (Nat.pair (codeFormula p) (codeFormula q))

/-- `LRV[⊤, ←]`: truth guards and past obligations, allowing both comparisons and all
ordinary temporal operators and signed-offset equality tests. -/
def pastFragment : Fragment :=
  ⟨true, false, false, true⟩

/-- Every Boolean variable occurring in the formula, including in obligation guards,
belongs to the environment. -/
def environmentBooleansOnly : GameFormula → Prop
  | .atom q => q.isLeft = true
  | .top | .offsetEq _ _ _ => True
  | .obligation _ _ _ p _ => environmentBooleansOnly p
  | .neg p | .next p | .prev p => environmentBooleansOnly p
  | .conj p q | .until p q | .since p q =>
      environmentBooleansOnly p ∧ environmentBooleansOnly q

section Digits

/-- The digit number `k` of `s` in base `b`. -/
private def dg (b s k : ℕ) : ℕ := s / b ^ k % b

/-- The number with the first `N` digits `f` in base `b`. -/
private def mk (b N : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range N, f i * b ^ i

private theorem mk_lt {b : ℕ} (N : ℕ) {f : ℕ → ℕ} (hf : ∀ i < N, f i < b) : mk b N f < b ^ N := by
  induction N with
  | zero => simp [mk]
  | succ N ih =>
    have h1 := ih fun i hi => hf i (by omega)
    have h2 := hf N (by omega)
    rw [mk, Finset.sum_range_succ, ← mk, pow_succ]
    calc mk b N f + f N * b ^ N < b ^ N + f N * b ^ N := by omega
      _ = (f N + 1) * b ^ N := by ring
      _ ≤ b * b ^ N := Nat.mul_le_mul_right _ h2
      _ = _ := by ring

private theorem dg_mk {b : ℕ} (N : ℕ) {f : ℕ → ℕ} (hf : ∀ i < N, f i < b) {k : ℕ} (hk : k < N) :
    dg b (mk b N f) k = f k := by
  induction N with
  | zero => omega
  | succ N ih =>
    have hb : 0 < b := by have := hf k hk; omega
    have h1 := mk_lt N fun i hi => hf i (by omega)
    rw [mk, Finset.sum_range_succ, ← mk, dg]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · rw [← ih (fun i hi => hf i (by omega)) h, dg]
      obtain ⟨c, hc⟩ : ∃ c, N = k + 1 + c := ⟨N - (k + 1), by omega⟩
      have : f N * b ^ N = b ^ k * (b * (f N * b ^ c)) := by rw [hc]; ring
      rw [this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
    · rw [Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt h1, zero_add,
        Nat.mod_eq_of_lt (hf k hk)]

private theorem dg_ext {b : ℕ} (_hb : 0 < b) (N : ℕ) : ∀ {s s' : ℕ}, s < b ^ N → s' < b ^ N →
    (∀ k < N, dg b s k = dg b s' k) → s = s' := by
  induction N with
  | zero => intro s s' h h' _; simp at h h'; omega
  | succ N ih =>
    intro s s' h h' hd
    have h0 := hd 0 (by omega)
    simp only [dg, pow_zero, Nat.div_one] at h0
    have h1 : s / b = s' / b := by
      refine ih (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at h))
        (Nat.div_lt_of_lt_mul (by rwa [pow_succ, mul_comm] at h')) fun k hk => ?_
      have := hd (k + 1) (by omega)
      simpa only [dg, pow_succ', ← Nat.div_div_eq_div_mul] using this
    rw [← Nat.div_add_mod s b, ← Nat.div_add_mod s' b, h0, h1]

private theorem dg_lt {b : ℕ} (hb : 0 < b) (s k : ℕ) : dg b s k < b := Nat.mod_lt _ hb

/-- A finite function stored in one number. -/
private def ap (F i : ℕ) : ℕ := dg F.unpair.1 F.unpair.2 i

private theorem exists_ap (f : ℕ → ℕ) (N : ℕ) : ∃ F, ∀ i < N, ap F i = f i := by
  refine ⟨Nat.pair (∑ i ∈ Finset.range N, f i + 1) (mk (∑ i ∈ Finset.range N, f i + 1) N f),
    fun i hi => ?_⟩
  rw [ap, Nat.unpair_pair]
  refine dg_mk N (fun i hi => ?_) hi
  have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
  omega

/-- The truth set of a predicate, on the numbers below `N`. -/
private noncomputable def bs (N : ℕ) (P : ℕ → Prop) : ℕ := by
  classical exact mk 2 N fun i => if P i then 1 else 0

private theorem bs_lt (N : ℕ) (P : ℕ → Prop) : bs N P < 2 ^ N := by
  classical
  exact mk_lt N fun i _ => by split_ifs <;> omega

private theorem dg_bs {N : ℕ} {P : ℕ → Prop} {k : ℕ} (hk : k < N) : dg 2 (bs N P) k = 1 ↔ P k := by
  classical
  have : dg 2 (bs N P) k = if P k then 1 else 0 :=
    dg_mk N (fun i _ => by split_ifs <;> omega) hk
  rw [this]
  split_ifs with h <;> simp [h]

private theorem dg_two (s k : ℕ) : dg 2 s k = 0 ∨ dg 2 s k = 1 := by
  have := dg_lt (b := 2) (by omega) s k
  omega

private theorem dg_iff {s s' k : ℕ} (h : dg 2 s k = 1 ↔ dg 2 s' k = 1) : dg 2 s k = dg 2 s' k := by
  rcases dg_two s k with h1 | h1 <;> rcases dg_two s' k with h2 | h2 <;> simp_all

end Digits

section Potentials

variable {V E C : Type*}

/-- The edges of `l` form a walk from `s` to `t`. -/
private def Walk (src tgt : E → V) : V → List E → V → Prop
  | s, [], t => s = t
  | s, e :: l, t => src e = s ∧ Walk src tgt (tgt e) l t

private theorem walk_append {src tgt : E → V} {l₁ l₂ : List E} {s t : V} :
    Walk src tgt s (l₁ ++ l₂) t ↔ ∃ u, Walk src tgt s l₁ u ∧ Walk src tgt u l₂ t := by
  induction l₁ generalizing s with
  | nil => simp [Walk]
  | cons e l ih => simp [Walk, ih, and_assoc]

/-- Farkas' lemma over the rationals, by induction on the number of functionals. -/
private theorem farkas_rat {W ι : Type*} [AddCommGroup W] [Module ℚ W] (s : Finset ι) :
    ∀ (α : ι → W →ₗ[ℚ] ℚ) (γ : W →ₗ[ℚ] ℚ), (∀ x, (∀ i ∈ s, α i x ≤ 0) → γ x ≤ 0) →
      ∃ u : ι → ℚ, (∀ i, 0 ≤ u i) ∧ γ = ∑ i ∈ s, u i • α i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro α γ h
    refine ⟨fun _ => 0, fun _ => le_rfl, ?_⟩
    ext x
    have h1 := h x (by simp)
    have h2 := h (-x) (by simp)
    simp only [map_neg] at h2
    simp only [Finset.sum_empty, LinearMap.zero_apply]
    linarith
  | insert m s hm ih =>
    intro α γ h
    by_cases hγ : ∀ x, (∀ i ∈ s, α i x ≤ 0) → γ x ≤ 0
    · obtain ⟨u, hu, he⟩ := ih α γ hγ
      refine ⟨Function.update u m 0, fun i => ?_, ?_⟩
      · by_cases hi : i = m
        · subst hi; simp
        · simp [Function.update_of_ne hi, hu i]
      · rw [Finset.sum_insert hm, he]
        simp only [Function.update_self, zero_smul, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hm)]
    · push Not at hγ
      obtain ⟨y, hy, hγy⟩ := hγ
      have hmy : 0 < α m y := by
        by_contra hcon
        refine absurd (h y fun i hi => ?_) (not_le.mpr hγy)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact not_lt.mp hcon
        · exact hy i hi
      set z : W := (α m y)⁻¹ • y with hz
      have hmz : α m z = 1 := by simp [hz, hmy.ne']
      have hiz : ∀ i ∈ s, α i z ≤ 0 := fun i hi => by
        simp only [hz, map_smul, smul_eq_mul]
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hmy.le) (hy i hi)
      have hγz : 0 ≤ γ z := by
        simp only [hz, map_smul, smul_eq_mul]
        exact mul_nonneg (inv_nonneg.mpr hmy.le) hγy.le
      obtain ⟨u, hu, he⟩ := ih (fun i => α i - α i z • α m) (γ - γ z • α m) (fun x hx => by
        have := h (x - α m x • z) fun i hi => by
          rcases Finset.mem_insert.mp hi with rfl | hi
          · simp [hmz]
          · have := hx i hi
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at this
            simp only [map_sub, map_smul, smul_eq_mul]
            linarith
        simp only [map_sub, map_smul, smul_eq_mul] at this
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        linarith)
      refine ⟨Function.update u m (γ z - ∑ i ∈ s, u i * α i z), fun i => ?_, ?_⟩
      · by_cases hi : i = m
        · subst hi
          simp only [Function.update_self, sub_nonneg]
          exact (Finset.sum_nonpos fun j hj =>
            mul_nonpos_of_nonneg_of_nonpos (hu j) (hiz j hj)).trans hγz
        · simp [Function.update_of_ne hi, hu i]
      · rw [Finset.sum_insert hm, Function.update_self]
        have hs : ∑ i ∈ s, Function.update u m (γ z - ∑ i ∈ s, u i * α i z) i • α i =
            ∑ i ∈ s, u i • α i := Finset.sum_congr rfl fun i hi => by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hm)]
        rw [hs]
        ext x
        have := congrArg (fun f : W →ₗ[ℚ] ℚ => f x) he
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
          mul_sub, Finset.sum_sub_distrib] at this
        simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply,
          sub_mul, Finset.sum_mul]
        have h3 : ∑ i ∈ s, u i * (α i z * α m x) = ∑ i ∈ s, u i * α i z * α m x :=
          Finset.sum_congr rfl fun i _ => by ring
        linarith

section Euler

variable [Fintype E] [DecidableEq E]

private theorem sum_map_eq_count (l : List E) (f : E → ℤ) :
    (l.map f).sum = ∑ e, (l.count e : ℤ) * f e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.count_cons, beq_iff_eq]
    push_cast
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

omit [Fintype E] [DecidableEq E] in
private theorem walk_sum {src tgt : E → V} (h : V → ℤ) {l : List E} {s t : V}
    (hl : Walk src tgt s l t) : (l.map fun e => h (tgt e) - h (src e)).sum = h t - h s := by
  induction l generalizing s with
  | nil => simp [show s = t from hl]
  | cons e l ih =>
    obtain ⟨rfl, hl⟩ := hl
    simp [ih hl]

/-- A flow of value one from `w` to `u` contains a walk from `w` to `u`. -/
private theorem exists_walk_of_flow {src tgt : E → V} (n : ℕ) :
    ∀ (y : E → ℕ) (w u : V), ∑ e, y e = n →
      (∀ h : V → ℤ, ∑ e, (y e : ℤ) * (h (tgt e) - h (src e)) = h u - h w) →
      ∃ l, Walk src tgt w l u ∧ ∀ e, l.count e ≤ y e := by
  classical
  induction n with
  | zero =>
    intro y w u hy hf
    refine ⟨[], ?_, by simp⟩
    have h0 : ∀ e, y e = 0 := by simpa using hy
    by_contra hne
    have := hf (Pi.single w 1)
    have hne' : u ≠ w := fun h => hne h.symm
    simp [h0, hne'] at this
  | succ n ih =>
    intro y w u hy hf
    by_cases hwu : w = u
    · exact ⟨[], hwu, by simp⟩
    · have h1 := hf (Pi.single w 1)
      have hne' : u ≠ w := fun h => hwu h.symm
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne'] at h1
      obtain ⟨e, he, hsrc⟩ : ∃ e, 0 < y e ∧ src e = w := by
        by_contra hcon
        push Not at hcon
        have : (0 : ℤ) ≤ ∑ e, (y e : ℤ) *
            ((Pi.single w 1 : V → ℤ) (tgt e) - (Pi.single w 1 : V → ℤ) (src e)) := by
          refine Finset.sum_nonneg fun e _ => ?_
          rcases Nat.eq_zero_or_pos (y e) with h0 | h0
          · simp [h0]
          · rw [Pi.single_eq_of_ne (hcon e h0), sub_zero]
            refine mul_nonneg (by positivity) ?_
            by_cases h' : tgt e = w
            · simp [h']
            · simp [h']
        omega
      have hsplit : ∀ f : E → ℤ, ∑ e', (y e' : ℤ) * f e' =
          ∑ e', ((y - Pi.single e 1 : E → ℕ) e' : ℤ) * f e' + f e := fun f => by
        have : ∀ e', (y e' : ℤ) = ((y - Pi.single e 1 : E → ℕ) e' : ℤ) +
            if e' = e then 1 else 0 := fun e' => by
          by_cases h' : e' = e
          · subst h'
            simp only [Pi.sub_apply, Pi.single_eq_same, ite_true]
            omega
          · simp [h']
        simp only [this, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      obtain ⟨l, hl, hc⟩ := ih (y - Pi.single e 1) (tgt e) u (by
          have := hsplit fun _ => 1
          simp only [mul_one] at this
          have h2 : ((∑ e', y e' : ℕ) : ℤ) = n + 1 := by rw [hy]; push_cast; ring
          push_cast at h2
          have h3 : ((∑ e', (y - Pi.single e 1 : E → ℕ) e' : ℕ) : ℤ) = n := by
            push_cast
            linarith
          exact_mod_cast h3) (fun h => by
          have := hsplit fun e' => h (tgt e') - h (src e')
          rw [hf h, hsrc] at this
          linarith)
      refine ⟨e :: l, ⟨hsrc, hl⟩, fun e' => ?_⟩
      have := hc e'
      by_cases h' : e' = e
      · subst h'
        simp only [Pi.sub_apply, Pi.single_eq_same] at this
        simp only [List.count_cons_self]
        omega
      · rw [List.count_cons_of_ne (fun h'' => h' h''.symm)]
        exact this.trans (by simp)

/-- A closed walk can absorb any balanced flow supported on its edges. -/
private theorem exists_walk_add_flow {src tgt : E → V} (n : ℕ) :
    ∀ (y : E → ℕ) (v : V) (W : List E), ∑ e, y e ≤ n →
      (∀ h : V → ℤ, ∑ e, (y e : ℤ) * (h (tgt e) - h (src e)) = 0) →
      Walk src tgt v W v → (∀ e, 0 < y e → e ∈ W) →
      ∃ W', Walk src tgt v W' v ∧ ∀ e, W'.count e = W.count e + y e := by
  induction n with
  | zero =>
    intro y v W hy _ hW _
    have h0 : ∀ e, y e = 0 := by simpa using hy
    exact ⟨W, hW, by simp [h0]⟩
  | succ n ih =>
    intro y v W hy hf hW hs
    by_cases h0 : ∀ e, y e = 0
    · exact ⟨W, hW, by simp [h0]⟩
    · push Not at h0
      obtain ⟨e, he⟩ := h0
      have hpos : 0 < y e := Nat.pos_of_ne_zero he
      have hy1 : ∀ e', (y e' : ℤ) = ((y - Pi.single e 1 : E → ℕ) e' : ℤ) +
          if e' = e then 1 else 0 := fun e' => by
        by_cases h' : e' = e
        · subst h'
          simp only [Pi.sub_apply, Pi.single_eq_same, ite_true]
          omega
        · simp [h']
      obtain ⟨Z, hZ, hcZ⟩ := exists_walk_of_flow (src := src) (tgt := tgt) _
        (y - Pi.single e 1) (tgt e) (src e) rfl (fun h => by
          have := hf h
          simp only [hy1, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
            Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
          linarith)
      have hC : Walk src tgt (src e) (e :: Z) (src e) := ⟨rfl, hZ⟩
      have hcC : ∀ e', (e :: Z).count e' ≤ y e' := fun e' => by
        have h1 := hcZ e'
        have h2 := hy1 e'
        rw [List.count_cons]
        by_cases h' : e' = e
        · subst h'
          simp only [beq_self_eq_true, ite_true] at h2 ⊢
          omega
        · have h'' : ¬ e = e' := fun h => h' h.symm
          simp only [h', ite_false, beq_iff_eq, h''] at h2 ⊢
          omega
      obtain ⟨A, B, rfl⟩ := List.append_of_mem (hs e hpos)
      obtain ⟨u, hA, hB⟩ := walk_append.mp hW
      have hu : src e = u := hB.1
      subst hu
      obtain ⟨W', hW', hc'⟩ := ih (fun e' => y e' - (e :: Z).count e') v
        (A ++ ((e :: Z) ++ (e :: B))) (by
          have h1 : ∑ e', (y e' - (e :: Z).count e') < ∑ e', y e' :=
            Finset.sum_lt_sum (fun _ _ => Nat.sub_le _ _)
              ⟨e, Finset.mem_univ _, by simp only [List.count_cons_self]; omega⟩
          omega) (fun h => by
          have h1 := walk_sum h hC
          rw [sum_map_eq_count] at h1
          have h2 := hf h
          have h3 : ∀ e', ((y e' - (e :: Z).count e' : ℕ) : ℤ) =
              (y e' : ℤ) - ((e :: Z).count e' : ℤ) := fun e' => Nat.cast_sub (hcC e')
          simp only [h3, sub_mul, Finset.sum_sub_distrib, h1, h2]
          ring)
        (walk_append.mpr ⟨_, hA, walk_append.mpr ⟨_, hC, hB⟩⟩)
        (fun e' he' => by
          have := hs e' (by omega)
          simp only [List.mem_append] at this ⊢
          tauto)
      refine ⟨W', hW', fun e' => ?_⟩
      have h1 := hcC e'
      rw [hc' e']
      simp only [List.count_append]
      omega

end Euler

end Potentials

section Ranks

variable {V E N : Type*} [Fintype N]

/-- A level `(lam, h)` does not increase from `x` to `y`, and drops by at least `k`. -/
private def TightO (r : (V → N → ℕ) × (V → ℕ)) (x : V) (p : N → ℕ) (q : N → ℕ∞) (y : V) (k :
  ℕ) : Prop :=
  r.1 x = r.1 y ∧ (∀ n, q n = ⊤ → r.1 x n = 0) ∧
    ∑ n, r.1 x n * (q n).toNat + r.2 y + k ≤ ∑ n, r.1 x n * p n + r.2 x

/-- The move from `x` to `y` is tight on a prefix of the levels, and then strictly decreasing. -/
private def LexO : List ((V → N → ℕ) × (V → ℕ)) → V → (N → ℕ) → (N → ℕ∞) → V → Prop
  | [], _, _, _, _ => False
  | r :: R, x, p, q, y => TightO r x p q y 1 ∨ (TightO r x p q y 0 ∧ LexO R x p q y)

/-- A nonempty set of positions with credits that can be continued forever inside `S`. -/
private def Credit (src tgt : E → V) (pre : E → N → ℕ) (post : E → N → ℕ∞) (S : Finset E)
    (T : Set (V × (N → ℕ))) : Prop :=
  T.Nonempty ∧ ∀ p ∈ T, ∃ e ∈ S, src e = p.1 ∧ ∃ c', (tgt e, c') ∈ T ∧
    ∀ n, (c' n : ℕ∞) + pre e n ≤ p.2 n + post e n

/-- One step along an edge of `S`. -/
private def Step (src tgt : E → V) (S : Finset E) (x y : V) : Prop := ∃ e ∈ S, src e = x ∧ tgt e = y

private theorem walk_reach {src tgt : E → V} {S : Finset E} {l : List E} {s t : V}
    (h : Walk src tgt s l t) (hl : ∀ e ∈ l, e ∈ S) :
    Relation.ReflTransGen (Step src tgt S) s t := by
  induction l generalizing s with
  | nil => rw [show s = t from h]
  | cons e l ih =>
    obtain ⟨rfl, h⟩ := h
    exact .head ⟨e, hl e (by simp), rfl, rfl⟩ (ih h fun e' he' => hl e' (by simp [he']))

private theorem reach_walk {src tgt : E → V} {S : Finset E} {s t : V}
    (h : Relation.ReflTransGen (Step src tgt S) s t) :
    ∃ l, Walk src tgt s l t ∧ ∀ e ∈ l, e ∈ S := by
  induction h with
  | refl => exact ⟨[], rfl, by simp⟩
  | tail _ h ih =>
    obtain ⟨l, hl, hs⟩ := ih
    obtain ⟨e, he, rfl, rfl⟩ := h
    refine ⟨l ++ [e], walk_append.mpr ⟨_, hl, rfl, rfl⟩, fun e' he' => ?_⟩
    rcases List.mem_append.mp he' with h | h
    · exact hs _ h
    · simp only [List.mem_singleton] at h
      exact h ▸ he

open scoped Classical in
/-- Sum of `pre` demands on coordinate `n` along `l` up to the first `⊤` refill (ignoring finite
post supplies; a sufficient credit bound). -/
private noncomputable def cost (pre : E → N → ℕ) (post : E → N → ℕ∞) (n : N) : List E → ℕ
  | [] => 0
  | e :: l => if post e n = ⊤ then 0 else pre e n + cost pre post n l

omit [Fintype N] in
private theorem cost_append {pre : E → N → ℕ} {post : E → N → ℕ∞} {n : N} {l r : List E}
    (h : ∃ e ∈ l, post e n = ⊤) : cost pre post n (l ++ r) = cost pre post n l := by
  classical
  induction l with
  | nil => simp at h
  | cons e l ih =>
    simp only [List.cons_append, cost]
    by_cases he : post e n = ⊤
    · simp [he]
    · rw [ite_eq_right he, ite_eq_right he, ih]
      obtain ⟨e', h', h''⟩ := h
      rcases List.mem_cons.mp h' with rfl | h'
      · exact absurd h'' he
      · exact ⟨e', h', h''⟩

omit [Fintype N] in
open scoped Classical in
/-- A closed walk along which no coordinate loses gives a credit set. -/
private theorem credit_of_walk {src tgt : E → V} {pre : E → N → ℕ} {post : E → N → ℕ∞} {S :
  Finset E}
    {v : V} {W : List E} (hW : Walk src tgt v W v) (h0 : W ≠ []) (hS : ∀ e ∈ W, e ∈ S)
    (hsum : ∀ n, (∃ e ∈ W, post e n = ⊤) ∨
      (W.map fun e => pre e n).sum ≤ (W.map fun e => (post e n).toNat).sum) :
    ∃ T, Credit src tgt pre post S T := by
  let c : List E → List E → N → ℕ := fun A B n =>
    if ∃ e ∈ W, post e n = ⊤ then cost pre post n (B ++ A)
    else (A.map fun e => (post e n).toNat).sum + (B.map fun e => pre e n).sum
  refine ⟨{p | ∃ A B, W = A ++ B ∧ B ≠ [] ∧ Walk src tgt v A p.1 ∧ Walk src tgt p.1 B v ∧
    p.2 = c A B}, ⟨(v, c [] W), [], W, rfl, h0, rfl, hW, rfl⟩, ?_⟩
  rintro ⟨x, d⟩ ⟨A, B, hAB, hB, hA, hBw, rfl⟩
  obtain ⟨e, B, rfl⟩ := List.exists_cons_of_ne_nil hB
  obtain ⟨hsrc, hBw⟩ := hBw
  have heW : e ∈ W := by simp [hAB]
  have key : ∀ n, (c (A ++ [e]) B n : ℕ∞) + pre e n ≤ c A (e :: B) n + post e n := by
    intro n
    by_cases hn : ∃ e ∈ W, post e n = ⊤
    · by_cases he : post e n = ⊤
      · simp [he]
      · have hc : cost pre post n (B ++ (A ++ [e])) = cost pre post n (B ++ A) := by
          rw [← List.append_assoc]
          refine cost_append ?_
          obtain ⟨e', h', h''⟩ := hn
          have hne : e' ≠ e := fun h => he (h ▸ h'')
          refine ⟨e', ?_, h''⟩
          rw [hAB] at h'
          simp only [List.mem_append, List.mem_cons, hne, false_or] at h' ⊢
          exact h'.symm
        simp only [c, ite_eq_left hn, hc, List.cons_append, cost, ite_eq_right he]
        have : (pre e n : ℕ∞) + cost pre post n (B ++ A) = cost pre post n (B ++ A) + pre e n :=
          add_comm _ _
        push_cast
        rw [← this]
        exact le_self_add
    · have he : post e n ≠ ⊤ := fun h => hn ⟨e, heW, h⟩
      obtain ⟨p, hp⟩ := ENat.ne_top_iff_exists.mp he
      simp only [c, ite_eq_right hn, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        List.map_nil, List.sum_nil, ← hp, ENat.toNat_natCast]
      norm_cast
      omega
  refine ⟨e, hS e heW, hsrc, ?_⟩
  by_cases hB0 : B = []
  · subst hB0
    have htv : tgt e = v := hBw
    refine ⟨c [] W, ⟨[], W, rfl, h0, htv ▸ rfl, htv ▸ hW, rfl⟩, fun n => le_trans ?_ (key n)⟩
    gcongr
    simp only [c]
    split_ifs with hn
    · simp [hAB]
    · have := (hsum n).resolve_left hn
      rw [hAB] at this
      simpa [hAB] using this
  · exact ⟨c (A ++ [e]) B, ⟨A ++ [e], B, by simp [hAB], hB0,
      walk_append.mpr ⟨x, hA, hsrc, rfl⟩, hBw, rfl⟩, key⟩

private theorem exists_denominator {ι : Type*} [Finite ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
  refine ⟨k * (q i).num, ?_⟩
  rw [hk]
  push_cast
  have : ((q i).den : ℚ) * q i = (q i).num := Rat.den_mul_eq_num (q i)
  calc ((q i).den : ℚ) * k * q i = k * (((q i).den : ℚ) * q i) := by ring
    _ = _ := by rw [this]

end Ranks

section Dichotomy

variable {V E N : Type*} [Finite V] [Finite E] [Finite N]

open scoped Classical in
/-- Linear programming on one component: a positive balanced flow, or a decreasing level. -/
private theorem flow_or_level [Fintype E] [Fintype N] (src tgt : E → V) (pre : E → N → ℕ)
    (post : E → N → ℕ∞) (H : Finset E) :
    (∃ y : E → ℕ, (∀ e, 0 < y e ↔ e ∈ H) ∧
      (∀ h : V → ℤ, ∑ e, (y e : ℤ) * (h (tgt e) - h (src e)) = 0) ∧
      ∀ n, (∃ e ∈ H, post e n = ⊤) ∨
        ∑ e, y e * pre e n ≤ ∑ e, y e * (post e n).toNat) ∨
    ∃ e1 ∈ H, ∃ (lam : N → ℕ) (h : V → ℕ), (∀ n, (∃ e ∈ H, post e n = ⊤) → lam n = 0) ∧
      ∀ e ∈ H, ∑ n, lam n * (post e n).toNat + h (tgt e) + (if e = e1 then 1 else 0) ≤
        ∑ n, lam n * pre e n + h (src e) := by
  have := Fintype.ofFinite V
  let w : E → N → ℚ := fun e n => ((post e n).toNat : ℚ) - pre e n
  let lin : (E → ℚ) → (E → ℚ) →ₗ[ℚ] ℚ := fun c => ∑ e ∈ H, c e • LinearMap.proj e
  have lin_apply : ∀ c y, lin c y = ∑ e ∈ H, c e * y e := fun c y => by
    simp [lin, LinearMap.sum_apply]
  have lin_single : ∀ c, ∀ e ∈ H, lin c (Pi.single e 1) = c e := fun c e he => by
    rw [lin_apply, Finset.sum_eq_single e]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · exact fun h => absurd he h
  let circ : V → E → ℚ := fun x e => (if tgt e = x then 1 else 0) - (if src e = x then 1 else 0)
  let α : E ⊕ (V ⊕ V) ⊕ N → (E → ℚ) →ₗ[ℚ] ℚ := fun i => match i with
    | .inl e => -LinearMap.proj e
    | .inr (.inl (.inl x)) => lin (circ x)
    | .inr (.inl (.inr x)) => lin (fun e => -circ x e)
    | .inr (.inr n) => if ∃ e ∈ H, post e n = ⊤ then 0 else lin (fun e => -w e n)
  by_cases hfeas : ∀ e1 ∈ H, ∃ y : E → ℚ, (∀ i, α i y ≤ 0) ∧ 0 < y e1
  · left
    choose! Y hY hYp using hfeas
    set t : E → ℚ := ∑ e ∈ H, Y e with ht
    have hα : ∀ i, α i t ≤ 0 := fun i => by
      rw [ht, map_sum]
      exact Finset.sum_nonpos fun e he => hY e he i
    have hnn : ∀ e' ∈ H, ∀ e, 0 ≤ Y e' e := fun e' he' e => by
      have := hY e' he' (.inl e)
      simpa [α] using this
    have htp : ∀ e ∈ H, 0 < t e := fun e he => by
      rw [ht, Finset.sum_apply]
      exact Finset.sum_pos' (fun e' he' => hnn e' he' e) ⟨e, he, hYp e he⟩
    obtain ⟨D, hD, hz⟩ := exists_denominator t
    choose z hz using hz
    have hD' : (0 : ℚ) < D := by exact_mod_cast hD
    let y : E → ℕ := fun e => if e ∈ H then (z e).toNat else 0
    have hy : ∀ e ∈ H, ((y e : ℕ) : ℚ) = D * t e := fun e he => by
      have h1 : (0 : ℚ) < z e := by rw [← hz]; exact mul_pos hD' (htp e he)
      have h2 : 0 ≤ z e := by exact_mod_cast h1.le
      simp only [y, ite_eq_left he]
      rw [hz]
      exact_mod_cast Int.toNat_of_nonneg h2
    have hy0 : ∀ e, e ∉ H → y e = 0 := fun e he => by simp [y, he]
    have hsum : ∀ f : E → ℚ, ∑ e, (y e : ℚ) * f e = D * ∑ e ∈ H, f e * t e := fun f => by
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ H)]
      · refine Finset.sum_congr rfl fun e he => ?_
        rw [hy e he]
        ring
      · intro e _ he
        simp [hy0 e he]
    have hcirc : ∀ x, ∑ e ∈ H, circ x e * t e = 0 := fun x => by
      have h1 := hα (.inr (.inl (.inl x)))
      have h2 := hα (.inr (.inl (.inr x)))
      simp only [α, lin_apply, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    refine ⟨y, fun e => ⟨fun h => ?_, fun he => ?_⟩, fun h => ?_, fun n => ?_⟩
    · by_contra he
      simp [hy0 e he] at h
    · have := mul_pos hD' (htp e he)
      rw [← hy e he] at this
      exact_mod_cast this
    · have h1 : ∑ e, (y e : ℚ) * ((h (tgt e) : ℚ) - h (src e)) = 0 := by
        rw [hsum]
        have : ∀ e, ((h (tgt e) : ℚ) - h (src e)) = ∑ x, (h x : ℚ) * circ x e := fun e => by
          simp only [circ, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        simp only [this, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_assoc, ← Finset.mul_sum, hcirc, mul_zero, Finset.sum_const_zero]
      exact_mod_cast h1
    · by_cases hn : ∃ e ∈ H, post e n = ⊤
      · exact .inl hn
      · right
        have h1 := hα (.inr (.inr n))
        simp only [α, ite_eq_right hn, lin_apply, neg_mul, Finset.sum_neg_distrib] at h1
        have h2 := hsum fun e => w e n
        have h3 : 0 ≤ ∑ e, (y e : ℚ) * w e n := by
          rw [h2]
          exact mul_nonneg hD'.le (by linarith)
        simp only [w, mul_sub, Finset.sum_sub_distrib] at h3
        have h4 : ∑ e, (y e : ℚ) * pre e n ≤ ∑ e, (y e : ℚ) * (post e n).toNat := by linarith
        exact_mod_cast h4
  · right
    push Not at hfeas
    obtain ⟨e1, he1, hf⟩ := hfeas
    obtain ⟨u, hu, hγ⟩ := farkas_rat Finset.univ α (LinearMap.proj e1)
      (fun y hy => hf y fun i => hy i (Finset.mem_univ i))
    refine ⟨e1, he1, ?_⟩
    let g : V → ℚ := fun x => u (.inr (.inl (.inr x))) - u (.inr (.inl (.inl x)))
    let lq : N → ℚ := fun n => if ∃ e ∈ H, post e n = ⊤ then 0 else u (.inr (.inr n))
    have hlq : ∀ n, 0 ≤ lq n := fun n => by
      simp only [lq]
      split_ifs
      · exact le_rfl
      · exact hu _
    have key : ∀ e ∈ H, ∑ n, lq n * w e n + g (tgt e) - g (src e) +
        (if e = e1 then 1 else 0) ≤ 0 := fun e he => by
      have h1 := congrArg (fun f : (E → ℚ) →ₗ[ℚ] ℚ => f (Pi.single e 1)) hγ
      simp only [Fintype.sum_sum_type, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, LinearMap.coe_proj, Function.eval] at h1
      have h2 : ∑ e', u (.inl e') * α (.inl e') (Pi.single e 1) = -u (.inl e) := by
        rw [Finset.sum_eq_single e]
        · simp [α]
        · intro b _ hb
          simp [α, Pi.single_eq_of_ne hb]
        · simp
      have h3 : ∑ x, u (.inr (.inl (.inl x))) * α (.inr (.inl (.inl x))) (Pi.single e 1) =
          u (.inr (.inl (.inl (tgt e)))) - u (.inr (.inl (.inl (src e)))) := by
        simp only [α, lin_single _ e he, circ, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have h4 : ∑ x, u (.inr (.inl (.inr x))) * α (.inr (.inl (.inr x))) (Pi.single e 1) =
          -(u (.inr (.inl (.inr (tgt e)))) - u (.inr (.inl (.inr (src e))))) := by
        simp only [α, lin_single _ e he, circ, mul_sub, mul_ite, mul_one, mul_zero, mul_neg,
          Finset.sum_neg_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
      have h5 : ∑ n, u (.inr (.inr n)) * α (.inr (.inr n)) (Pi.single e 1) =
          -∑ n, lq n * w e n := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [α, lq]
        split_ifs with hn
        · simp
        · rw [lin_single _ e he]
          ring
      rw [h2, h3, h4, h5] at h1
      have h6 : (Pi.single e 1 : E → ℚ) e1 = if e = e1 then 1 else 0 := by
        by_cases h : e = e1
        · subst h
          simp
        · simp [h]
      rw [h6] at h1
      have h7 := hu (.inl e)
      simp only [g]
      linarith
    obtain ⟨D, hD, hz⟩ := exists_denominator (Sum.elim lq g)
    choose z hz using hz
    have hD' : (1 : ℚ) ≤ D := by exact_mod_cast hD
    have hzl : ∀ n, 0 ≤ z (.inl n) := fun n => by
      have h1 : (0 : ℚ) ≤ z (.inl n) := by
        rw [← hz]
        exact mul_nonneg (by linarith) (hlq n)
      exact_mod_cast h1
    let m : ℤ := ∑ x, |z (.inr x)|
    have hm : ∀ x, 0 ≤ z (.inr x) + m := fun x => by
      have h1 : |z (.inr x)| ≤ m :=
        Finset.single_le_sum (f := fun x => |z (.inr x)|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ x)
      have h2 := neg_abs_le (z (.inr x))
      omega
    refine ⟨fun n => (z (.inl n)).toNat, fun x => (z (.inr x) + m).toNat, fun n hn => ?_,
      fun e he => ?_⟩
    · have h1 := hz (.inl n)
      simp only [Sum.elim_inl, lq, ite_eq_left hn, mul_zero] at h1
      have h2 : z (.inl n) = 0 := by exact_mod_cast h1.symm
      simp [h2]
    · have h1 := key e he
      have hl : ∀ n, (((z (.inl n)).toNat : ℕ) : ℚ) = D * lq n := fun n => by
        have h2 := hz (.inl n)
        simp only [Sum.elim_inl] at h2
        rw [h2]
        exact_mod_cast Int.toNat_of_nonneg (hzl n)
      have hr : ∀ x, (((z (.inr x) + m).toNat : ℕ) : ℚ) = D * g x + m := fun x => by
        have h2 := hz (.inr x)
        simp only [Sum.elim_inr] at h2
        rw [h2]
        exact_mod_cast Int.toNat_of_nonneg (hm x)
      have h3 : (∑ n, (((z (.inl n)).toNat : ℕ) : ℚ) * ((post e n).toNat : ℚ)) +
          (((z (.inr (tgt e)) + m).toNat : ℕ) : ℚ) + (if e = e1 then 1 else 0) ≤
          (∑ n, (((z (.inl n)).toNat : ℕ) : ℚ) * (pre e n : ℚ)) +
          (((z (.inr (src e)) + m).toNat : ℕ) : ℚ) := by
        simp only [hl, hr]
        have h4 : ∑ n, D * lq n * ((post e n).toNat : ℚ) - ∑ n, D * lq n * (pre e n : ℚ) =
            D * ∑ n, lq n * w e n := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => ?_
          simp only [w]
          ring
        have h5 : (if e = e1 then (1 : ℚ) else 0) ≤ D * (if e = e1 then 1 else 0) := by
          split_ifs <;> linarith
        have h6 := mul_nonpos_of_nonneg_of_nonpos (by linarith : (0 : ℚ) ≤ D) h1
        have h7 : (D : ℚ) * (∑ n, lq n * w e n + g (tgt e) - g (src e) +
            (if e = e1 then 1 else 0)) = D * ∑ n, lq n * w e n + D * g (tgt e) -
            D * g (src e) + D * (if e = e1 then 1 else 0) := by ring
        rw [h7] at h6
        linarith
      exact_mod_cast h3

end Dichotomy

section Dichotomy

variable {V E N : Type*} [Finite V] [Finite E] [Fintype N]

open scoped Classical in
/-- In a finite weighted graph, either every edge is ranked lexicographically, or some positions
have credits that can be continued forever. -/
private theorem ranks_or_credit (src tgt : E → V) (pre : E → N → ℕ) (post : E → N → ℕ∞) :
    ∀ S : Finset E, (∃ R, ∀ e ∈ S, LexO R (src e) (pre e) (post e) (tgt e)) ∨
      ∃ T, Credit src tgt pre post S T := by
  have := Fintype.ofFinite V
  have := Fintype.ofFinite E
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  have mono : ∀ e, (∃ T, Credit src tgt pre post (S.erase e) T) →
      ∃ T, Credit src tgt pre post S T := by
    rintro e ⟨T, hT, h⟩
    refine ⟨T, hT, fun p hp => ?_⟩
    obtain ⟨e', he', h⟩ := h p hp
    exact ⟨e', Finset.mem_of_mem_erase he', h⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨e0, he0⟩
  · exact .inl ⟨[], by simp⟩
  by_cases hc : ∀ e ∈ S, Relation.ReflTransGen (Step src tgt S) (tgt e) (src e)
  · set C : V → Prop := fun x => Relation.ReflTransGen (Step src tgt S) (src e0) x ∧
      Relation.ReflTransGen (Step src tgt S) x (src e0) with hC
    have hstep : ∀ e ∈ S, Relation.ReflTransGen (Step src tgt S) (src e) (tgt e) :=
      fun e he => .single ⟨e, he, rfl, rfl⟩
    have hCC : ∀ e ∈ S, (C (src e) ↔ C (tgt e)) := fun e he =>
      ⟨fun h => ⟨h.1.trans (hstep e he), (hc e he).trans h.2⟩,
        fun h => ⟨h.1.trans (hc e he), (hstep e he).trans h.2⟩⟩
    rcases flow_or_level src tgt pre post (S.filter fun e => C (src e)) with
      ⟨y, hy, hbal, hn⟩ | ⟨e1, he1, lam, h, hlam, hle⟩
    · right
      have hcov : ∀ H : Finset E, H ⊆ S.filter (fun e => C (src e)) →
          ∃ W, Walk src tgt (src e0) W (src e0) ∧ (∀ e ∈ W, e ∈ S) ∧ ∀ e ∈ H, e ∈ W := by
        intro H
        induction H using Finset.induction_on with
        | empty => exact fun _ => ⟨[], rfl, by simp, by simp⟩
        | insert e H _ ihH =>
          intro hH
          obtain ⟨W, hW, hWS, hWH⟩ := ihH fun a ha => hH (Finset.mem_insert_of_mem ha)
          obtain ⟨heS, heC⟩ := Finset.mem_filter.mp (hH (Finset.mem_insert_self e H))
          obtain ⟨A, hA, hAS⟩ := reach_walk heC.1
          obtain ⟨B, hB, hBS⟩ := reach_walk ((hCC e heS).mp heC).2
          refine ⟨W ++ (A ++ e :: B), walk_append.mpr ⟨_, hW, walk_append.mpr
            ⟨_, hA, rfl, hB⟩⟩, fun a ha => ?_, fun a ha => ?_⟩
          · simp only [List.mem_append, List.mem_cons] at ha
            rcases ha with h | h | rfl | h
            · exact hWS a h
            · exact hAS a h
            · exact heS
            · exact hBS a h
          · rcases Finset.mem_insert.mp ha with rfl | ha
            · simp
            · simp [hWH a ha]
      obtain ⟨W, hW, hWS, hWH⟩ := hcov _ subset_rfl
      have hWC : ∀ e ∈ W, e ∈ S.filter fun e => C (src e) := by
        intro e he
        obtain ⟨A, B, rfl⟩ := List.append_of_mem he
        obtain ⟨x, hA, hx, hB⟩ := walk_append.mp hW
        subst hx
        refine Finset.mem_filter.mpr ⟨hWS e he, walk_reach hA fun a ha => hWS a (by simp [ha]),
          (hstep e (hWS e he)).trans (walk_reach hB fun a ha => hWS a (by simp [ha]))⟩
      have he0H : e0 ∈ S.filter fun e => C (src e) :=
        Finset.mem_filter.mpr ⟨he0, .refl, .refl⟩
      have hWpos : 0 < W.length := List.length_pos_of_mem (hWH e0 he0H)
      have hcnt : ∀ e, W.count e ≤ W.length * y e := fun e => by
        by_cases he : e ∈ W
        · have h1 := (hy e).mpr (hWC e he)
          exact List.count_le_length.trans (Nat.le_mul_of_pos_right _ h1)
        · simp [List.count_eq_zero_of_not_mem he]
      obtain ⟨W', hW', hc'⟩ := exists_walk_add_flow (src := src) (tgt := tgt) _
        (fun e => W.length * y e - W.count e) (src e0) W le_rfl (fun h => by
          have h1 := walk_sum h hW
          rw [sum_map_eq_count, sub_self] at h1
          have h2 := hbal h
          have h3 : ∀ e, ((W.length * y e - W.count e : ℕ) : ℤ) =
              (W.length : ℤ) * y e - W.count e := fun e => by
            rw [Nat.cast_sub (hcnt e)]
            push_cast
            ring
          simp only [h3, sub_mul, Finset.sum_sub_distrib, h1, mul_assoc, ← Finset.mul_sum, h2]
          ring) hW (fun e he => hWH e ((hy e).mp (Nat.pos_of_ne_zero fun h0 => by
            simp [h0] at he)))
      have hc2 : ∀ e, W'.count e = W.length * y e := fun e => by
        rw [hc' e]
        have := hcnt e
        omega
      have hmem : ∀ e, e ∈ W' ↔ e ∈ S.filter fun e => C (src e) := fun e => by
        rw [← hy e, ← List.count_pos_iff, hc2]
        exact ⟨fun h => Nat.pos_of_mul_pos_left h, fun h => Nat.mul_pos hWpos h⟩
      refine credit_of_walk hW' (fun h => ?_) (fun e he =>
        (Finset.mem_filter.mp ((hmem e).mp he)).1) fun n => ?_
      · have := (hmem e0).mpr he0H
        simp [h] at this
      · rcases hn n with ⟨e, he, h⟩ | h
        · exact .inl ⟨e, (hmem e).mpr he, h⟩
        · right
          have hs : ∀ f : E → ℕ, (W'.map f).sum = W.length * ∑ e, y e * f e := fun f => by
            have h1 := sum_map_eq_count W' fun e => (f e : ℤ)
            simp only [hc2] at h1
            have h2 : ((W'.map f).sum : ℤ) = (W'.map fun e => (f e : ℤ)).sum := by
              induction W' with
              | nil => simp
              | cons a l _ =>
                rw [Nat.cast_list_sum, List.map_map]
                rfl
            have h3 : ((W'.map f).sum : ℤ) = ((W.length * ∑ e, y e * f e : ℕ) : ℤ) := by
              rw [h2, h1]
              push_cast
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun e _ => by ring
            exact_mod_cast h3
          rw [hs, hs]
          exact Nat.mul_le_mul_left _ h
    · obtain ⟨he1S, he1C⟩ := Finset.mem_filter.mp he1
      rcases ih _ (Finset.erase_ssubset he1S) with ⟨R, hR⟩ | hT
      · left
        refine ⟨(fun x => if C x then lam else 0, fun x => if C x then h x else 0) :: R,
          fun e he => ?_⟩
        have ht : TightO (fun x => if C x then lam else 0, fun x => if C x then h x else 0)
            (src e) (pre e) (post e) (tgt e) (if e = e1 then 1 else 0) := by
          by_cases heC : C (src e)
          · have heC' := (hCC e he).mp heC
            have heH : e ∈ S.filter fun e => C (src e) := Finset.mem_filter.mpr ⟨he, heC⟩
            refine ⟨by simp [heC, heC'], fun n hn => ?_, ?_⟩
            · simpa [heC] using hlam n ⟨e, heH, hn⟩
            · simpa [heC, heC'] using hle e heH
          · have heC' : ¬C (tgt e) := fun h' => heC ((hCC e he).mpr h')
            have hne : e ≠ e1 := fun h' => heC (h' ▸ he1C)
            exact ⟨by simp [heC, heC'], fun n _ => by simp [heC], by simp [heC, heC', hne]⟩
        by_cases hee : e = e1
        · exact .inl (by simpa [hee] using ht)
        · exact .inr ⟨by simpa [hee] using ht, hR e (Finset.mem_erase.mpr ⟨hee, he⟩)⟩
      · exact .inr (mono e1 hT)
  · push Not at hc
    obtain ⟨e1, he1, hne⟩ := hc
    rcases ih _ (Finset.erase_ssubset he1) with ⟨R, hR⟩ | hT
    · left
      let F : V → Finset V := fun x =>
        Finset.univ.filter fun z => Relation.ReflTransGen (Step src tgt S) x z
      have hF : ∀ e ∈ S, F (tgt e) ⊆ F (src e) := fun e he z hz => by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        exact .head ⟨e, he, rfl, rfl⟩ hz
      refine ⟨(fun _ _ => 0, fun x => (F x).card) :: R, fun e he => ?_⟩
      by_cases hee : e = e1
      · subst hee
        refine .inl ⟨rfl, fun _ _ => rfl, ?_⟩
        have hlt : F (tgt e) ⊂ F (src e) := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨hF e he, fun h => hne ?_⟩
          have : src e ∈ F (src e) := by
            simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
            exact .refl
          rw [← h] at this
          simpa [F] using this
        simpa using Finset.card_lt_card hlt
      · exact .inr ⟨⟨rfl, fun _ _ => rfl, by simpa using Finset.card_le_card (hF e he)⟩,
          hR e (Finset.mem_erase.mpr ⟨hee, he⟩)⟩
    · exact .inr (mono e1 hT)

end Dichotomy

section Splitting

variable {V A E N : Type*} [Fintype V]

open scoped Classical in
/-- If the environment has no good positional choice of letters, then the system has credits that
work against every letter. -/
private theorem split_credit (src tgt : E → V) (lt : E → A) (pre : E → N → ℕ) (post : E → N → ℕ∞)
    [Fintype E] (k : ℕ) : ∀ C : V → Finset A, ∑ x, (C x).card ≤ k → (∀ x, (C x).Nonempty) →
      (∀ τ : V → A, (∀ x, τ x ∈ C x) →
        ∃ T, Credit src tgt pre post (Finset.univ.filter fun e => lt e = τ (src e)) T) →
      ∃ T : Set (V × (N → ℕ)), T.Nonempty ∧ ∀ p ∈ T, ∀ a ∈ C p.1, ∃ e, lt e = a ∧ src e = p.1 ∧
        ∃ c', (tgt e, c') ∈ T ∧ ∀ n, (c' n : ℕ∞) + pre e n ≤ p.2 n + post e n := by
  induction k with
  | zero =>
    intro C hk hC hno
    have hV : IsEmpty V := ⟨fun x => by
      have h1 := Finset.single_le_sum (f := fun x => (C x).card) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
      have h2 := (hC x).card_pos
      omega⟩
    obtain ⟨T, ⟨p, _⟩, _⟩ := hno (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    exact isEmptyElim p.1
  | succ k ih =>
    intro C hk hC hno
    by_cases h1 : ∃ x0, 1 < (C x0).card
    · obtain ⟨x0, hx0⟩ := h1
      obtain ⟨a, ha⟩ := hC x0
      have hup : ∀ D : Finset A, D ⊆ C x0 → D.Nonempty → D.card < (C x0).card →
          ∃ T : Set (V × (N → ℕ)), T.Nonempty ∧ ∀ p ∈ T, ∀ a ∈ Function.update C x0 D p.1,
            ∃ e, lt e = a ∧ src e = p.1 ∧ ∃ c', (tgt e, c') ∈ T ∧
              ∀ n, (c' n : ℕ∞) + pre e n ≤ p.2 n + post e n := by
        intro D hD hD0 hDc
        have hsub : ∀ x, Function.update C x0 D x ⊆ C x := fun x => by
          by_cases hx : x = x0
          · subst hx
            simpa only [Function.update_self] using hD
          · simp [Function.update_of_ne hx]
        refine ih _ ?_ (fun x => ?_) fun τ hτ => hno τ fun x => hsub x (hτ x)
        · have : ∑ x, (Function.update C x0 D x).card < ∑ x, (C x).card :=
            Finset.sum_lt_sum (fun x _ => Finset.card_le_card (hsub x))
              ⟨x0, Finset.mem_univ _, by simpa using hDc⟩
          omega
        · by_cases hx : x = x0
          · subst hx
            simpa using hD0
          · simpa [Function.update_of_ne hx] using hC x
      obtain ⟨T1, hT1, h1⟩ :=
        hup {a} (by simpa using ha) (Finset.singleton_nonempty a) (by simpa using hx0)
      obtain ⟨T2, hT2, h2⟩ := hup ((C x0).erase a) (Finset.erase_subset _ _)
        (Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega))
        (Finset.card_erase_lt_of_mem ha)
      by_cases hm1 : ∃ c, (x0, c) ∈ T1
      · by_cases hm2 : ∃ c, (x0, c) ∈ T2
        · obtain ⟨m1, hm1⟩ := hm1
          obtain ⟨m2, hm2⟩ := hm2
          obtain ⟨TT, hTT⟩ : ∃ TT : Set (V × (N → ℕ)), ∀ p, p ∈ TT ↔
              (∃ c1 c2, (p.1, c1) ∈ T1 ∧ (x0, c2) ∈ T2 ∧ p.2 = c1 + c2) ∨
              ∃ c1 c2, (x0, c1) ∈ T1 ∧ (p.1, c2) ∈ T2 ∧ p.2 = c1 + c2 := ⟨{p | _}, fun _ => Iff.rfl⟩
          have go1 : ∀ x c1 c2, (x, c1) ∈ T1 → (x0, c2) ∈ T2 →
              ∀ b ∈ Function.update C x0 {a} x, ∃ e, lt e = b ∧ src e = x ∧
              ∃ c', (tgt e, c') ∈ TT ∧ ∀ n, (c' n : ℕ∞) + pre e n ≤ (c1 + c2) n + post e n := by
            intro x c1 c2 hc1 hc2 b hb
            obtain ⟨e, he, hs, c', hc', hle⟩ := h1 _ hc1 b hb
            refine ⟨e, he, hs, c' + c2, (hTT _).mpr (.inl ⟨c', c2, hc', hc2, rfl⟩), fun n => ?_⟩
            simp only [Pi.add_apply]
            push_cast
            calc ((c' n : ℕ∞) + c2 n) + pre e n = (c' n + pre e n) + c2 n := by ring
              _ ≤ (c1 n + post e n) + c2 n := add_le_add (hle n) le_rfl
              _ = _ := by ring
          have go2 : ∀ x c1 c2, (x0, c1) ∈ T1 → (x, c2) ∈ T2 →
              ∀ b ∈ Function.update C x0 ((C x0).erase a) x, ∃ e, lt e = b ∧ src e = x ∧
              ∃ c', (tgt e, c') ∈ TT ∧ ∀ n, (c' n : ℕ∞) + pre e n ≤ (c1 + c2) n + post e n := by
            intro x c1 c2 hc1 hc2 b hb
            obtain ⟨e, he, hs, c', hc', hle⟩ := h2 _ hc2 b hb
            refine ⟨e, he, hs, c1 + c', (hTT _).mpr (.inr ⟨c1, c', hc1, hc', rfl⟩), fun n => ?_⟩
            simp only [Pi.add_apply]
            push_cast
            calc ((c1 n : ℕ∞) + c' n) + pre e n = c1 n + (c' n + pre e n) := by ring
              _ ≤ c1 n + (c2 n + post e n) := add_le_add le_rfl (hle n)
              _ = _ := by ring
          refine ⟨TT, ⟨(x0, m1 + m2), (hTT _).mpr (.inl ⟨m1, m2, hm1, hm2, rfl⟩)⟩, ?_⟩
          rintro ⟨x, c⟩ hp b hb
          rw [hTT] at hp
          by_cases hx : x = x0
          · subst hx
            obtain ⟨c1, c2, hc1, hc2, rfl⟩ :
              ∃ c1 c2, (x, c1) ∈ T1 ∧ (x, c2) ∈ T2 ∧ c = c1 + c2 := by
              rcases hp with h | h <;> exact h
            by_cases hba : b = a
            · exact go1 x c1 c2 hc1 hc2 b (by simp [hba])
            · exact go2 x c1 c2 hc1 hc2 b (by simp [hba, show b ∈ C x from hb])
          · rcases hp with ⟨c1, c2, hc1, hc2, hc⟩ | ⟨c1, c2, hc1, hc2, hc⟩
            · rw [show c = c1 + c2 from hc]
              exact go1 x c1 c2 hc1 hc2 b (by rwa [Function.update_of_ne hx])
            · rw [show c = c1 + c2 from hc]
              exact go2 x c1 c2 hc1 hc2 b (by rwa [Function.update_of_ne hx])
        · refine ⟨T2, hT2, fun p hp b hb => h2 p hp b ?_⟩
          have : p.1 ≠ x0 := fun h => hm2 ⟨p.2, h ▸ hp⟩
          rwa [Function.update_of_ne this]
      · refine ⟨T1, hT1, fun p hp b hb => h1 p hp b ?_⟩
        have : p.1 ≠ x0 := fun h => hm1 ⟨p.2, h ▸ hp⟩
        rwa [Function.update_of_ne this]
    · push Not at h1
      choose τ hτ using hC
      obtain ⟨T, hT, h⟩ := hno τ hτ
      refine ⟨T, hT, fun p hp a ha => ?_⟩
      obtain ⟨e, he, hs, h⟩ := h p hp
      have : a = τ p.1 := Finset.card_le_one.mp (h1 p.1) a ha _ (hτ p.1)
      exact ⟨e, by simpa [this, hs] using he, hs, h⟩

end Splitting

section WQO

/-- Every set in a well-quasi-order is dominated by a finite subset. -/
private theorem exists_finite_basis {α : Type*} [Preorder α] [WellQuasiOrderedLE α] (S : Set α) :
    ∃ T : Finset α, (∀ t ∈ T, t ∈ S) ∧ ∀ s ∈ S, ∃ t ∈ T, t ≤ s := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists (fun x => x ∈ S) (fun x y => ¬x ≤ y)
    fun T hT => hcon T hT
  obtain ⟨m, n, hmn, hle⟩ := wellQuasiOrdered_le f
  exact hr m n hmn hle

end WQO

section Abstract

variable {Q A N : Type*}

/-- An option of the system: the next state, the tokens consumed, and the tokens produced. -/
private abbrev Opt (Q N : Type*) := Q × (N → ℕ) × (N → ℕ∞)

/-- A set of positions in which the system can stay against every letter. -/
private def Ind (O : Q → A → Set (Opt Q N)) (S : Set (Q × (N → ℕ))) : Prop :=
  ∀ p ∈ S, ∀ a, ∃ o ∈ O p.1 a, (∀ n, o.2.1 n ≤ p.2 n) ∧ ∃ v', (o.1, v') ∈ S ∧
    ∀ n, (v' n : ℕ∞) ≤ ((p.2 n - o.2.1 n : ℕ) : ℕ∞) + o.2.2 n

/-- The system can play forever from this position. -/
private def Win (O : Q → A → Set (Opt Q N)) (q : Q) (v : N → ℕ) : Prop := ∃ S, Ind O S ∧ (q, v) ∈ S

private theorem win_step {O : Q → A → Set (Opt Q N)} {q : Q} {v : N → ℕ} (h : Win O q v) (a : A) :
    ∃ o ∈ O q a, (∀ n, o.2.1 n ≤ v n) ∧ ∃ v', Win O o.1 v' ∧
      ∀ n, (v' n : ℕ∞) ≤ ((v n - o.2.1 n : ℕ) : ℕ∞) + o.2.2 n := by
  obtain ⟨S, hS, hv⟩ := h
  obtain ⟨o, ho, hp, v', hv', hle⟩ := hS _ hv a
  exact ⟨o, ho, hp, v', ⟨S, hS, hv'⟩, hle⟩

private theorem win_of_ind {O : Q → A → Set (Opt Q N)} (S : Set (Q × (N → ℕ)))
    (hS : ∀ p ∈ S, ∀ a, ∃ o ∈ O p.1 a, (∀ n, o.2.1 n ≤ p.2 n) ∧
      ∃ v', ((o.1, v') ∈ S ∨ Win O o.1 v') ∧
        ∀ n, (v' n : ℕ∞) ≤ ((p.2 n - o.2.1 n : ℕ) : ℕ∞) + o.2.2 n) :
    ∀ p ∈ S, Win O p.1 p.2 := by
  intro p hp
  refine ⟨S ∪ {p | Win O p.1 p.2}, ?_, .inl hp⟩
  rintro p (hp | hp) a
  · exact hS p hp a
  · obtain ⟨o, ho, hp, v', hv', hle⟩ := win_step hp a
    exact ⟨o, ho, hp, v', .inr hv', hle⟩

private theorem win_mono {O : Q → A → Set (Opt Q N)} {q : Q} {v w : N → ℕ} (h : Win O q v)
    (hvw : ∀ n, v n ≤ w n) : Win O q w := by
  refine win_of_ind {p | ∃ v, Win O p.1 v ∧ ∀ n, v n ≤ p.2 n} (fun p hp a => ?_) (q, w)
    ⟨v, h, hvw⟩
  obtain ⟨v, hv, hle⟩ := hp
  obtain ⟨o, ho, hpre, v', hv', hle'⟩ := win_step hv a
  refine ⟨o, ho, fun n => (hpre n).trans (hle n), v', .inr hv', fun n => (hle' n).trans ?_⟩
  have := hle n
  gcongr

/-- The new value of a coordinate, truncated at `B`; the value `B` is absorbing. -/
private noncomputable def nv (B u p : ℕ) (q : ℕ∞) : ℕ := if u = B then B else (min (B :
  ℕ∞) (((u - p : ℕ) : ℕ∞) + q)).toNat

private theorem nv_le (B u p : ℕ) (q : ℕ∞) : nv B u p q ≤ B := by
  unfold nv
  split_ifs
  · exact le_rfl
  · exact ENat.toNat_le_of_le_natCast (min_le_left _ _)

private theorem nv_coe {B u p : ℕ} {q : ℕ∞} (h : u ≠ B) :
    (nv B u p q : ℕ∞) = min (B : ℕ∞) (((u - p : ℕ) : ℕ∞) + q) := by
  rw [nv, ite_eq_right h]
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top B) (min_le_left _ _))

/-- Winning positions can be truncated at a uniform bound. -/
private theorem exists_trunc [Finite Q] [Finite N] (O : Q → A → Set (Opt Q N)) :
    ∃ B0 : ℕ, ∀ B, B0 ≤ B → ∀ q v, Win O q v → Win O q fun n => min (v n) B := by
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite N
  choose T hT hT' using fun q => exists_finite_basis {v : N → ℕ | Win O q v}
  refine ⟨∑ q, ∑ t ∈ T q, ∑ n, t n, fun B hB q v hv => ?_⟩
  obtain ⟨t, ht, htv⟩ := hT' q v hv
  refine win_mono (hT q t ht) fun n => le_min (htv n) (le_trans ?_ hB)
  calc t n ≤ ∑ n, t n :=
      Finset.single_le_sum (f := t) (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)
    _ ≤ ∑ t ∈ T q, ∑ n, t n :=
      Finset.single_le_sum (f := fun t : N → ℕ => ∑ n, t n) (fun _ _ => Nat.zero_le _) ht
    _ ≤ _ := Finset.single_le_sum (f := fun q => ∑ t ∈ T q, ∑ n, t n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ q)

end Abstract

section RankSound

open Filter

variable {V N : Type*} [Fintype N]

/-- Lexicographic ranks exclude infinite paths along which every coordinate is either refilled
infinitely often or paid for by actual credits. -/
private theorem lex_sound (R : List ((V → N → ℕ) × (V → ℕ))) : ∀ (x : ℕ → V) (p : ℕ → N → ℕ)
    (q : ℕ → N → ℕ∞), (∀ᶠ i in atTop, LexO R (x i) (p i) (q i) (x (i + 1))) →
    (∀ n, (∃ᶠ i in atTop, q i n = ⊤) ∨ ∃ c : ℕ → ℕ, ∀ᶠ i in atTop,
      (c (i + 1) : ℕ∞) + p i n ≤ c i + q i n) → False := by
  classical
  induction R with
  | nil =>
    intro x p q h _
    obtain ⟨i, hi⟩ := h.exists
    exact hi
  | cons r R ih =>
    intro x p q h hc
    have ht : ∀ᶠ i in atTop, TightO r (x i) (p i) (q i) (x (i + 1)) 0 := h.mono fun i hi => by
      rcases hi with ⟨h1, h2, h3⟩ | hi
      · exact ⟨h1, h2, by omega⟩
      · exact hi.1
    by_cases hs : ∃ᶠ i in atTop, TightO r (x i) (p i) (q i) (x (i + 1)) 1
    · obtain ⟨T, hT⟩ := eventually_atTop.mp ht
      have hlam : ∀ m, r.1 (x (T + m)) = r.1 (x T) := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => rw [← ih, ← Nat.add_assoc, (hT (T + m) (by omega)).1]
      have hlam' : ∀ i ≥ T, r.1 (x i) = r.1 (x T) := fun i hi => by
        have := hlam (i - T)
        rwa [show T + (i - T) = i by omega] at this
      have hcr : ∀ n, ∃ c : ℕ → ℕ, ∀ᶠ i in atTop,
          r.1 (x T) n * c (i + 1) + r.1 (x T) n * p i n ≤
            r.1 (x T) n * c i + r.1 (x T) n * (q i n).toNat := by
        intro n
        rcases hc n with hn | ⟨c, hc⟩
        · obtain ⟨i, hi, hiT⟩ := (hn.and_eventually (eventually_ge_atTop T)).exists
          have h0 := (hT i hiT).2.1 n hi
          rw [hlam' i hiT] at h0
          exact ⟨fun _ => 0, .of_forall fun i => by simp [h0]⟩
        · refine ⟨c, (hc.and (eventually_ge_atTop T)).mono fun i hi => ?_⟩
          by_cases hq : q i n = ⊤
          · have h0 := (hT i hi.2).2.1 n hq
            rw [hlam' i hi.2] at h0
            simp [h0]
          · obtain ⟨z, hz⟩ := ENat.ne_top_iff_exists.mp hq
            have h1 := hi.1
            rw [← hz] at h1 ⊢
            rw [ENat.toNat_natCast, ← Nat.mul_add, ← Nat.mul_add]
            exact Nat.mul_le_mul_left _ (by exact_mod_cast h1)
      choose c hc using hcr
      obtain ⟨T', hT'⟩ := eventually_atTop.mp (eventually_all.mpr hc)
      let Φ : ℕ → ℕ := fun i => ∑ n, r.1 (x T) n * c n i + r.2 (x i)
      have hΦ : ∀ k, ∀ i ≥ max T T', TightO r (x i) (p i) (q i) (x (i + 1)) k →
          Φ (i + 1) + k ≤ Φ i := by
        intro k i hi hk
        have h1 := Finset.sum_le_sum fun n (_ : n ∈ Finset.univ) =>
          hT' i (le_of_max_le_right hi) n
        have h2 := hk.2.2
        rw [hlam' i (le_of_max_le_left hi)] at h2
        simp only [Finset.sum_add_distrib] at h1
        simp only [Φ]
        omega
      have hmono : ∀ m, Φ (max T T' + m) ≤ Φ (max T T') := by
        intro m
        induction m with
        | zero => exact le_rfl
        | succ m ih =>
          have := hΦ 0 (max T T' + m) (by omega) (hT _ (by omega))
          rw [← Nat.add_assoc]
          omega
      have hdrop : ∀ d : ℕ, ∃ i ≥ max T T', Φ i + d ≤ Φ (max T T') := by
        intro d
        induction d with
        | zero => exact ⟨_, le_rfl, le_rfl⟩
        | succ d ih =>
          obtain ⟨i, hi, hd⟩ := ih
          obtain ⟨j, hj, hs⟩ := (frequently_atTop.mp hs) i
          have h3 : ∀ m, Φ (i + m) ≤ Φ i := by
            intro m
            induction m with
            | zero => exact le_rfl
            | succ m ih =>
              have := hΦ 0 (i + m) (by omega) (hT _ (by omega))
              rw [← Nat.add_assoc]
              omega
          have h4 := h3 (j - i)
          rw [show i + (j - i) = j by omega] at h4
          have h5 := hΦ 1 j (by omega) hs
          exact ⟨j + 1, by omega, by omega⟩
      obtain ⟨i, _, hi⟩ := hdrop (Φ (max T T') + 1)
      omega
    · refine ih x p q ((h.and (not_frequently.mp hs)).mono fun i hi => ?_) hc
      rcases hi.1 with h1 | h1
      · exact absurd h1 hi.2
      · exact h1.2

end RankSound

section Segments

variable {Λ M : Type*}

/-- The factor of the word `w` from position `i` up to position `j`. -/
private def seg (w : ℕ → Λ) (i j : ℕ) : List Λ := (List.range' i (j - i)).map w

private theorem seg_append (w : ℕ → Λ) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    seg w i j ++ seg w j k = seg w i k := by
  unfold seg
  rw [← List.map_append]
  congr 1
  have h1 : i + (j - i) = j := by omega
  have h2 : k - i = (j - i) + (k - j) := by omega
  rw [h2, ← List.range'_append_1, h1]

private theorem seg_succ (w : ℕ → Λ) (k : ℕ) : seg w k (k + 1) = [w k] := by
  simp [seg]

private theorem seg_empty (w : ℕ → Λ) {i j : ℕ} (h : j ≤ i) : seg w i j = [] := by
  simp [seg, Nat.sub_eq_zero_of_le h]

/-- A profile of finite words is compatible with concatenation. -/
private def Cong (ρ : List Λ → M) : Prop :=
  ∀ u u' v v', ρ u = ρ u' → ρ v = ρ v' → ρ (u ++ v) = ρ (u' ++ v')

/-- The word is cut into a first factor of profile `f` and further factors of profile `e`. -/
private def Fact (ρ : List Λ → M) (w : ℕ → Λ) (f e : M) : Prop :=
  ∃ s : ℕ → ℕ, StrictMono s ∧ ρ (seg w 0 (s 0)) = f ∧ ∀ m, ρ (seg w (s m) (s (m + 1))) = e

end Segments

section Determinise

variable {Λ M : Type*} (ρ : List Λ → M) (Good : M → M → Prop)

/-- A list has two equal entries, at the indices `a < b`. -/
private def Dup (V : List M) (ab : ℕ × ℕ) : Prop :=
  ab.1 < ab.2 ∧ ab.2 < V.length ∧ V[ab.1]? = V[ab.2]?

open scoped Classical in
/-- Indices of two equal entries, when there are any. -/
private noncomputable def dup (V : List M) : Option (ℕ × ℕ) :=
  if h : ∃ ab, Dup V ab then some h.choose else none

private theorem dup_some {V : List M} {ab : ℕ × ℕ} (h : dup V = some ab) : Dup V ab := by
  unfold dup at h
  split_ifs at h with h'
  cases h
  exact h'.choose_spec

private theorem dup_none {V : List M} (h : dup V = none) (ab : ℕ × ℕ) : ¬Dup V ab := by
  unfold dup at h
  split_ifs at h with h'
  exact fun h => h' ⟨ab, h⟩

/-- States of the deterministic automaton: profiles of the suffixes from the leaders, profiles
between the leaders, and the index and quality of the last merge. -/
private abbrev DState (M : Type*) := List M × List (List M) × ℕ × Prop

open scoped Classical in
/-- Multiply a profile by a letter. -/
private noncomputable def mulc (c : Λ) (m : M) : M := if h :
  ∃ u, ρ u = m then ρ (h.choose ++ [c]) else m

private theorem mulc_spec {ρ : List Λ → M} (hρ : Cong ρ) (c : Λ) (u : List Λ) :
    mulc ρ c (ρ u) = ρ (u ++ [c]) := by
  have h : ∃ v, ρ v = ρ u := ⟨u, rfl⟩
  rw [mulc, dite_eq_left h]
  exact hρ _ _ _ _ h.choose_spec rfl

/-- The lists after reading a letter, before merging. -/
private noncomputable def pre1 (V : List M) (c : Λ) : List M := V.map (mulc ρ c) ++ [ρ [c]]

/-- The table after reading a letter, before merging. -/
private def pre2 (V : List M) (T : List (List M)) : List (List M) :=
  List.zipWith (fun r v => r ++ [v]) T V ++ [V.map (fun _ => ρ []) ++ [ρ []]]

/-- One step of the deterministic automaton. -/
private noncomputable def dstep (B : ℕ) (q : DState M) (c : Λ) : DState M :=
  match dup (pre1 ρ q.1 c) with
  | none => (pre1 ρ q.1 c, pre2 ρ q.1 q.2.1, B, False)
  | some ab => ((pre1 ρ q.1 c).eraseIdx ab.2,
      ((pre2 ρ q.1 q.2.1).eraseIdx ab.2).map (fun r => r.eraseIdx ab.2), ab.1,
      ¬∃ f e, (pre2 ρ q.1 q.2.1)[0]?.bind (·[ab.2]?) = some f ∧
        (pre2 ρ q.1 q.2.1)[ab.1]?.bind (·[ab.2]?) = some e ∧ Good f e)

/-- The run of the deterministic automaton on a word. -/
private noncomputable def drun (B : ℕ) (w : ℕ → Λ) : ℕ → DState M
  | 0 => ([], [], B, False)
  | k + 1 => dstep ρ Good B (drun B w k) (w k)

/-- The leaders after reading `k` letters. -/
private noncomputable def lead (B : ℕ) (w : ℕ → Λ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    match dup (pre1 ρ (drun ρ Good B w k).1 (w k)) with
    | none => lead B w k ++ [k]
    | some ab => (lead B w k ++ [k]).eraseIdx ab.2

variable {ρ Good}

private theorem mem_eraseIdx_of {l : List ℕ} {i x : ℕ} (h : x ∈ l.eraseIdx i) : x ∈ l :=
  List.mem_of_mem_eraseIdx h

private theorem lead_lt (B : ℕ) (w : ℕ → Λ) (k : ℕ) : ∀ i ∈ lead ρ Good B w k, i < k := by
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    have h1 : ∀ i ∈ lead ρ Good B w k ++ [k], i < k + 1 := fun i hi => by
      rcases List.mem_append.mp hi with h | h
      · exact (ih i h).trans (Nat.lt_succ_self k)
      · simp only [List.mem_singleton] at h
        omega
    intro i hi
    rw [lead] at hi
    split at hi
    · exact h1 i hi
    · exact h1 i (List.mem_of_mem_eraseIdx hi)

private theorem pre1_eq (hρ : Cong ρ) (w : ℕ → Λ) (k : ℕ) (p : List ℕ) (hp : ∀ i ∈ p, i < k) :
    pre1 ρ (p.map fun i => ρ (seg w i k)) (w k) =
      (p ++ [k]).map fun i => ρ (seg w i (k + 1)) := by
  rw [pre1, List.map_append, List.map_map]
  congr 1
  · refine List.map_congr_left fun i hi => ?_
    simp only [Function.comp_apply]
    rw [mulc_spec hρ, ← seg_succ w k, seg_append w (hp i hi).le (Nat.le_succ k)]
  · simp [seg_succ]

private theorem pre2_eq (w : ℕ → Λ) (k : ℕ) (p : List ℕ) (hp : ∀ i ∈ p, i < k) :
    pre2 ρ (p.map fun i => ρ (seg w i k)) (p.map fun i => p.map fun j => ρ (seg w i j)) =
      (p ++ [k]).map fun i => (p ++ [k]).map fun j => ρ (seg w i j) := by
  rw [pre2, List.zipWith_map, List.zipWith_self, List.map_append]
  congr 1
  · refine List.map_congr_left fun i _ => ?_
    simp
  · simp only [List.map_cons, List.map_nil, List.map_append, List.map_map]
    congr 2
    · refine List.map_congr_left fun i hi => ?_
      simp [seg_empty w (hp i hi).le]
    · simp [seg_empty w le_rfl]

private theorem drun_eq (hρ : Cong ρ) (B : ℕ) (w : ℕ → Λ) (k : ℕ) :
    (drun ρ Good B w k).1 = (lead ρ Good B w k).map (fun i => ρ (seg w i k)) ∧
    (drun ρ Good B w k).2.1 =
      (lead ρ Good B w k).map fun i => (lead ρ Good B w k).map fun j => ρ (seg w i j) := by
  induction k with
  | zero => simp [drun, lead]
  | succ k ih =>
    have hl := lead_lt (ρ := ρ) (Good := Good) B w k
    have e1 := pre1_eq hρ w k _ hl
    have e2 := pre2_eq (ρ := ρ) w k _ hl
    rw [← ih.1] at e1 e2
    rw [← ih.2] at e2
    rw [drun, dstep, lead]
    split
    · exact ⟨e1, e2⟩
    · refine ⟨?_, ?_⟩
      · rw [e1, List.eraseIdx_map]
      · simp only [e2, List.eraseIdx_map, List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp_apply, List.eraseIdx_map]

end Determinise

section DetCorrect

open Filter

variable {Λ M : Type*} {ρ : List Λ → M} {Good : M → M → Prop}

/-- A property holding infinitely often holds infinitely often with a fixed value in a finite
type. -/
private theorem freq_pigeon {α : Type*} [Finite α] {Q : ℕ → Prop} (h : ∃ᶠ k in atTop, Q k) (g :
  ℕ → α) :
    ∃ m, ∃ᶠ k in atTop, Q k ∧ g k = m := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ᶠ k in atTop, ∀ m, Q k → g k ≠ m := eventually_all.mpr fun m => by
    have := hcon m
    simpa [not_frequently] using this
  obtain ⟨k, hk, h2⟩ := (h.and_eventually h1).exists
  exact h2 _ hk rfl

private theorem lead_head (B : ℕ) (w : ℕ → Λ) (k : ℕ) :
  (lead ρ Good B w k ++ [k])[0]? = some 0 := by
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    have h1 : (lead ρ Good B w (k + 1))[0]? = some 0 := by
      rw [lead]
      split
      · exact ih
      · rename_i ab hab
        have := (dup_some hab).1
        rw [List.getElem?_eraseIdx_of_lt (by omega)]
        exact ih
    rw [List.getElem?_append_left, h1]
    by_contra hcon
    simp [List.getElem?_eq_none (not_lt.mp hcon)] at h1

private theorem step_cases (hρ : Cong ρ) (B : ℕ) (w : ℕ → Λ) (k : ℕ) :
    ((∀ ab, ¬Dup ((lead ρ Good B w k ++ [k]).map fun i => ρ (seg w i (k + 1))) ab) ∧
      lead ρ Good B w (k + 1) = lead ρ Good B w k ++ [k] ∧
      (drun ρ Good B w (k + 1)).2.2.1 = B) ∨
    ∃ a b i j, a < b ∧ (lead ρ Good B w k ++ [k])[a]? = some i ∧
      (lead ρ Good B w k ++ [k])[b]? = some j ∧ ρ (seg w i (k + 1)) = ρ (seg w j (k + 1)) ∧
      lead ρ Good B w (k + 1) = (lead ρ Good B w k ++ [k]).eraseIdx b ∧
      (drun ρ Good B w (k + 1)).2.2.1 = a ∧
      ((drun ρ Good B w (k + 1)).2.2.2 ↔ ¬Good (ρ (seg w 0 j)) (ρ (seg w i j))) := by
  have hl := lead_lt (ρ := ρ) (Good := Good) B w k
  have e1 := pre1_eq hρ w k _ hl
  have e2 := pre2_eq (ρ := ρ) w k _ hl
  rw [← (drun_eq hρ B w k).1] at e1 e2
  rw [← (drun_eq hρ B w k).2] at e2
  have h0 := lead_head (ρ := ρ) (Good := Good) B w k
  rcases hd : dup (pre1 ρ (drun ρ Good B w k).1 (w k)) with _ | ab
  · left
    refine ⟨fun ab => e1 ▸ dup_none hd ab, ?_, ?_⟩
    · rw [lead, hd]
    · rw [drun, dstep, hd]
  · right
    obtain ⟨hab, hb, he⟩ := dup_some hd
    rw [e1] at hb he
    simp only [List.length_map] at hb
    obtain ⟨j, hj⟩ : ∃ j, (lead ρ Good B w k ++ [k])[ab.2]? = some j :=
      ⟨_, List.getElem?_eq_getElem hb⟩
    obtain ⟨i, hi⟩ : ∃ i, (lead ρ Good B w k ++ [k])[ab.1]? = some i :=
      ⟨_, List.getElem?_eq_getElem (hab.trans hb)⟩
    refine ⟨ab.1, ab.2, i, j, hab, hi, hj, ?_, ?_, ?_, ?_⟩
    · rw [List.getElem?_map, List.getElem?_map, hi, hj] at he
      simpa using he
    · rw [lead, hd]
    · rw [drun, dstep, hd]
    · rw [drun, dstep, hd]
      simp only [e2, List.getElem?_map, h0, hi, hj, Option.map_some, Option.bind_some,
        Option.some.injEq, exists_eq_left', exists_and_left]

private theorem lead_length [Finite M] (hρ : Cong ρ) (B : ℕ) (w : ℕ → Λ) (k : ℕ) :
    (lead ρ Good B w k).length ≤ Nat.card M := by
  have := Fintype.ofFinite M
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    rcases step_cases (Good := Good) hρ B w k with ⟨h1, h2, _⟩ | ⟨a, b, i, j, _, _, hj, _, h2, _⟩
    · rw [h2]
      have hnd : ((lead ρ Good B w k ++ [k]).map fun i => ρ (seg w i (k + 1))).Nodup := by
        rw [List.nodup_iff_getElem?_ne_getElem?]
        exact fun a b hab hb he => h1 (a, b) ⟨hab, hb, he⟩
      have := hnd.length_le_card
      rwa [List.length_map, ← Nat.card_eq_fintype_card] at this
    · rw [h2]
      have hb : b < (lead ρ Good B w k ++ [k]).length := by
        by_contra hcon
        simp [List.getElem?_eq_none (not_lt.mp hcon)] at hj
      rw [List.length_eraseIdx_of_lt hb]
      simpa using ih

private theorem lead_sorted (hρ : Cong ρ) (B : ℕ) (w : ℕ → Λ) (k : ℕ) :
    (lead ρ Good B w k ++ [k]).Pairwise (· < ·) := by
  induction k with
  | zero => simp [lead]
  | succ k ih =>
    rw [List.pairwise_append]
    refine ⟨?_, by simp, fun a ha b hb => ?_⟩
    · rcases step_cases (Good := Good) hρ B w k with ⟨_, h2, _⟩ | ⟨a, b, i, j, _, _, _, _, h2, _⟩
      · rw [h2]
        exact ih
      · rw [h2]
        exact ih.sublist (List.eraseIdx_sublist _ _)
    · simp only [List.mem_singleton] at hb
      exact hb ▸ lead_lt B w (k + 1) a ha

private theorem not_mem_lead (B : ℕ) (w : ℕ → Λ) {k j : ℕ} (hj : j ≤ k)
    (h : j ∉ lead ρ Good B w (k + 1)) (m : ℕ) : j ∉ lead ρ Good B w (k + 1 + m) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro hcon
    have : j ∈ lead ρ Good B w (k + 1 + m) ++ [k + 1 + m] := by
      rw [← Nat.add_assoc, lead] at hcon
      split at hcon
      · exact hcon
      · exact List.mem_of_mem_eraseIdx hcon
    rcases List.mem_append.mp this with h | h
    · exact ih h
    · simp only [List.mem_singleton] at h
      omega

/-- The deterministic automaton recognises `P` by finitely many request-response pairs. -/
private theorem det_correct [Finite M] (hρ : Cong ρ) (P : (ℕ → Λ) → Prop)
    (hsat : ∀ w w' f e, Fact ρ w f e → Fact ρ w' f e → (P w ↔ P w'))
    (hG : ∀ f e, Good f e ↔ ∃ w, Fact ρ w f e ∧ P w) (w : ℕ → Λ) :
    P w ↔ ∀ a, (∃ᶠ k in atTop, (drun ρ Good (Nat.card M + 1) w (k + 1)).2.2.1 = a ∧
        (drun ρ Good (Nat.card M + 1) w (k + 1)).2.2.2) →
      ∃ᶠ k in atTop, (drun ρ Good (Nat.card M + 1) w (k + 1)).2.2.1 < a := by
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.card M + 1 := ⟨_, rfl⟩
  rw [← hB]
  set e : ℕ → ℕ := fun k => (drun ρ Good B w (k + 1)).2.2.1 with he
  set r : ℕ → Prop := fun k => (drun ρ Good B w (k + 1)).2.2.2 with hr
  have hstep := step_cases (Good := Good) hρ B w
  have hinf : ∃ᶠ k in atTop, e k < B := by
    intro hcon
    obtain ⟨N, hN⟩ := eventually_atTop.mp hcon
    have hlen : ∀ m, (lead ρ Good B w (N + m)).length = (lead ρ Good B w N).length + m := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rcases hstep (N + m) with ⟨_, h2, _⟩ | ⟨a, b, i, j, hab, _, hj, _, _, h2, _⟩
        · rw [← Nat.add_assoc, h2]
          simp [ih]
          omega
        · refine absurd ?_ (hN (N + m) (by omega))
          have hb : b < (lead ρ Good B w (N + m) ++ [N + m]).length := by
            by_contra hcon
            simp [List.getElem?_eq_none (not_lt.mp hcon)] at hj
          have := lead_length (Good := Good) hρ B w (N + m)
          simp only [List.length_append, List.length_singleton] at hb
          simp only [he, h2]
          omega
    have h1 := hlen B
    have h2 := lead_length (Good := Good) hρ B w (N + B)
    omega
  have hex : ∃ a, ∃ᶠ k in atTop, e k = a := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ᶠ k in atTop, ∀ a ∈ Finset.range B, e k ≠ a :=
      (eventually_all_finset _).mpr fun a _ => by simpa [not_frequently] using hcon a
    obtain ⟨k, hk, h2⟩ := (hinf.and_eventually h1).exists
    exact h2 _ (Finset.mem_range.mpr hk) rfl
  classical
  obtain ⟨a, ha, hmin⟩ : ∃ a, (∃ᶠ k in atTop, e k = a) ∧ ∀ a' < a, ¬∃ᶠ k in atTop, e k = a' :=
    ⟨Nat.find hex, Nat.find_spec hex, fun a' h => Nat.find_min hex h⟩
  have hlow : ∀ᶠ k in atTop, ¬e k < a := by
    have h1 : ∀ᶠ k in atTop, ∀ a' ∈ Finset.range a, e k ≠ a' :=
      (eventually_all_finset _).mpr fun a' h => by
        simpa [not_frequently] using hmin a' (Finset.mem_range.mp h)
    exact h1.mono fun k hk h => hk _ (Finset.mem_range.mpr h) rfl
  have haB : a < B := by
    by_contra hcon
    obtain ⟨k, hk, h2⟩ := (hinf.and_eventually hlow).exists
    omega
  obtain ⟨T0, hT0⟩ := eventually_atTop.mp hlow
  obtain ⟨k0, hk0, hek0⟩ := (frequently_atTop.mp ha) T0
  obtain ⟨i0, hi0⟩ : ∃ i0, (lead ρ Good B w (k0 + 1))[a]? = some i0 := by
    rcases hstep k0 with ⟨_, _, h2⟩ | ⟨a', b, i, j, hab, hi, _, _, h2, h3, _⟩
    · have : e k0 = B := h2
      omega
    · have : e k0 = a' := h3
      refine ⟨i, ?_⟩
      rw [h2, List.getElem?_eraseIdx_of_lt (by omega), ← hi]
      congr 1
      omega
  have hstay : ∀ m, (lead ρ Good B w (k0 + 1 + m))[a]? = some i0 := by
    intro m
    induction m with
    | zero => exact hi0
    | succ m ih =>
      have happ : (lead ρ Good B w (k0 + 1 + m) ++ [k0 + 1 + m])[a]? = some i0 := by
        rw [List.getElem?_append_left, ih]
        by_contra hcon
        simp [List.getElem?_eq_none (not_lt.mp hcon)] at ih
      rcases hstep (k0 + 1 + m) with ⟨_, h2, _⟩ | ⟨a', b, i, j, hab, _, _, _, h2, h3, _⟩
      · rw [← Nat.add_assoc, h2, happ]
      · have h4 : ¬e (k0 + 1 + m) < a := hT0 _ (by omega)
        have : e (k0 + 1 + m) = a' := h3
        rw [← Nat.add_assoc, h2, List.getElem?_eraseIdx_of_lt (by omega), happ]
  have hev : ∀ k, k0 + 1 ≤ k → e k = a → ∃ j, j ≤ k ∧ i0 ≤ k ∧
      ρ (seg w i0 (k + 1)) = ρ (seg w j (k + 1)) ∧ j ∈ lead ρ Good B w k ++ [k] ∧
      (∀ m, j ∉ lead ρ Good B w (k + 1 + m)) ∧
      (r k ↔ ¬Good (ρ (seg w 0 j)) (ρ (seg w i0 j))) := by
    intro k hk hka
    rcases hstep k with ⟨_, _, h2⟩ | ⟨a', b, i, j, hab, hi, hj, h1, h2, h3, h4⟩
    · have : e k = B := h2
      omega
    · obtain rfl : a' = a := h3.symm.trans hka
      have hs := hstay (k - (k0 + 1))
      rw [show k0 + 1 + (k - (k0 + 1)) = k by omega] at hs
      have happ : (lead ρ Good B w k ++ [k])[a']? = some i0 := by
        rw [List.getElem?_append_left, hs]
        by_contra hcon
        simp [List.getElem?_eq_none (not_lt.mp hcon)] at hs
      obtain rfl : i = i0 := by simpa [hi] using happ
      have hjm := List.mem_of_getElem? hj
      have hle : ∀ x ∈ lead ρ Good B w k ++ [k], x ≤ k := fun x hx => by
        rcases List.mem_append.mp hx with h | h
        · exact (lead_lt B w k x h).le
        · simp only [List.mem_singleton] at h
          exact h.le
      refine ⟨j, hle j hjm, hle i (List.mem_of_getElem? hi), h1, hjm,
        not_mem_lead B w (hle j hjm) ?_,
        h4⟩
      rw [h2]
      have hnd : (lead ρ Good B w k ++ [k]).Nodup := (lead_sorted hρ B w k).imp ne_of_lt
      obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hj
      intro hcon
      rw [List.mem_eraseIdx_iff_getElem?] at hcon
      obtain ⟨b', hb', hb''⟩ := hcon
      exact hb' ((List.Nodup.getElem?_inj hb hnd).mp (by rw [hb'',
        List.getElem?_eq_getElem hb])).symm
  choose! J hJk hik hJr hJm hJn hJg using hev
  have key : ∀ Q : ℕ → Prop, (∃ᶠ k in atTop, Q k) → (∀ k, Q k → k0 + 1 ≤ k ∧ e k = a) →
      ∃ k, Q k ∧ Fact ρ w (ρ (seg w 0 (J k))) (ρ (seg w i0 (J k))) := by
    intro Q hQ hQ'
    obtain ⟨⟨f, d⟩, hfd⟩ := freq_pigeon hQ
      fun k => (ρ (seg w 0 (J k)), ρ (seg w i0 (J k)))
    have hinfS : {k | Q k ∧ (ρ (seg w 0 (J k)), ρ (seg w i0 (J k))) = (f, d)}.Infinite :=
      Nat.frequently_atTop_iff_infinite.mp hfd
    have hinj : Set.InjOn J {k | Q k ∧ (ρ (seg w 0 (J k)), ρ (seg w i0 (J k))) = (f, d)} := by
      have aux : ∀ k k', Q k → Q k' → k < k' → J k ≠ J k' := by
        intro k k' hk hk' hlt heq
        obtain ⟨h1, h2⟩ := hQ' k hk
        obtain ⟨h1', h2'⟩ := hQ' k' hk'
        have h3 := hJm k' h1' h2'
        have h4 := hJk k h1 h2
        have h5 := hJn k h1 h2 (k' - (k + 1))
        rw [show k + 1 + (k' - (k + 1)) = k' by omega] at h5
        rcases List.mem_append.mp h3 with h | h
        · exact h5 (heq ▸ h)
        · simp only [List.mem_singleton] at h
          omega
      intro k hk k' hk' heq
      rcases lt_trichotomy k k' with h | h | h
      · exact absurd heq (aux k k' hk.1 hk'.1 h)
      · exact h
      · exact absurd heq.symm (aux k' k hk'.1 hk.1 h)
    have hnext : ∀ n, ∃ k, (Q k ∧ (ρ (seg w 0 (J k)), ρ (seg w i0 (J k))) = (f, d)) ∧ n < J k := by
      intro n
      obtain ⟨_, ⟨k, hk, rfl⟩, h⟩ := (hinfS.image hinj).exists_gt n
      exact ⟨k, hk, h⟩
    choose nx hnx hnx' using hnext
    let K : ℕ → ℕ := fun m => Nat.rec (nx 0) (fun _ k => nx k) m
    have hK : ∀ m, Q (K m) ∧ (ρ (seg w 0 (J (K m))), ρ (seg w i0 (J (K m)))) = (f, d) := by
      intro m
      cases m with
      | zero => exact hnx 0
      | succ m => exact hnx _
    have hKs : ∀ m, K m < J (K (m + 1)) := fun m => hnx' (K m)
    refine ⟨K 0, (hK 0).1, fun m => J (K m), strictMono_nat_of_lt_succ fun m => ?_, rfl,
      fun m => ?_⟩
    · obtain ⟨h1, h2⟩ := hQ' _ (hK m).1
      exact (hJk _ h1 h2).trans_lt (hKs m)
    · obtain ⟨h1, h2⟩ := hQ' _ (hK m).1
      have h3 := hJr _ h1 h2
      have h4 := hKs m
      have h5 : ρ (seg w (J (K m)) (J (K (m + 1)))) = ρ (seg w i0 (J (K (m + 1)))) := by
        rw [← seg_append w (show J (K m) ≤ K m + 1 by have := hJk _ h1 h2; omega)
            (show K m + 1 ≤ J (K (m + 1)) by omega),
          ← seg_append w (show i0 ≤ K m + 1 by have := hik _ h1 h2; omega)
            (show K m + 1 ≤ J (K (m + 1)) by omega)]
        exact hρ _ _ _ _ h3.symm rfl
      rw [h5]
      have h6 := congrArg Prod.snd (hK (m + 1)).2
      have h7 := congrArg Prod.snd (hK 0).2
      simp only at h6 h7
      rw [h6, h7]
  have hPG : ∀ f d, Fact ρ w f d → (P w ↔ Good f d) := fun f d hf =>
    ⟨fun h => (hG f d).mpr ⟨w, hf, h⟩, fun h => by
      obtain ⟨w', hw', h'⟩ := (hG f d).mp h
      exact (hsat w w' f d hf hw').mpr h'⟩
  have hge : ∀ᶠ k in atTop, k0 + 1 ≤ k := eventually_ge_atTop _
  by_cases hbad : ∃ᶠ k in atTop, e k = a ∧ r k
  · obtain ⟨k, ⟨⟨h1, h2⟩, h3⟩, hf⟩ := key (fun k => (e k = a ∧ r k) ∧ k0 + 1 ≤ k)
      (hbad.and_eventually hge) (fun k h => ⟨h.2, h.1.1⟩)
    have h4 := (hJg k h3 h1).mp h2
    refine ⟨fun h => absurd ((hPG _ _ hf).mp h) h4, fun h => ?_⟩
    exact absurd hlow (h a hbad)
  · obtain ⟨k, ⟨⟨h1, h2⟩, h3⟩, hf⟩ := key (fun k => (e k = a ∧ ¬r k) ∧ k0 + 1 ≤ k)
      ((by
        have : ∀ᶠ k in atTop, ¬(e k = a ∧ r k) := not_frequently.mp hbad
        exact (ha.and_eventually this).mono fun k hk => ⟨hk.1, fun h => hk.2 ⟨hk.1, h⟩⟩ :
        ∃ᶠ k in atTop, e k = a ∧ ¬r k).and_eventually hge) (fun k h => ⟨h.2, h.1.1⟩)
    have h4 : Good (ρ (seg w 0 (J k))) (ρ (seg w i0 (J k))) := by
      by_contra hcon
      exact h2 ((hJg k h3 h1).mpr hcon)
    refine ⟨fun _ a' ha' => ?_, fun _ => (hPG _ _ hf).mpr h4⟩
    rcases lt_trichotomy a' a with h | h | h
    · exact absurd (ha'.mono fun k hk => hk.1) (hmin a' h)
    · exact absurd (h ▸ ha') hbad
    · exact ha.mono fun k hk => lt_of_eq_of_lt hk h

end DetCorrect

section TableauAutomaton

open Filter

universe u₁ u₂ u₃

variable {Λ : Type u₁} {Θ : Type u₂} {M : Type u₃}

/-- An accepted run of the tableau over an infinite word. -/
private def Acc (St : Θ → Λ → Θ → Prop) (ful : Θ → M → Prop) (I : Set Θ) (w : ℕ → Λ) : Prop :=
  ∃ T : ℕ → Θ, T 0 ∈ I ∧ (∀ i, St (T i) (w i) (T (i + 1))) ∧ ∀ m, ∃ᶠ i in atTop, ful (T i) m

/-- The pairs of truth sets joined by a finite word, with the eventualities fulfilled on it. -/
private def prof (St : Θ → Λ → Θ → Prop) (ful : Θ → M → Prop) : List Λ → Set (Θ × Θ × Set M)
  | [] => {x | x.1 = x.2.1 ∧ x.2.2 = ∅}
  | c :: u => {x | ∃ T F, St x.1 c T ∧ (T, x.2.1, F) ∈ prof St ful u ∧ x.2.2 = {m | ful x.1 m} ∪ F}

private theorem prof_append (St : Θ → Λ → Θ → Prop) (ful : Θ → M → Prop) (u v : List Λ) (T T' : Θ)
    (F : Set M) : (T, T', F) ∈ prof St ful (u ++ v) ↔ ∃ T1 F1 F2, (T, T1, F1) ∈ prof St ful u ∧
      (T1, T', F2) ∈ prof St ful v ∧ F = F1 ∪ F2 := by
  induction u generalizing T F with
  | nil =>
    simp only [List.nil_append, prof, Set.mem_ofPred_eq]
    constructor
    · exact fun h => ⟨T, ∅, F, ⟨rfl, rfl⟩, h, by simp⟩
    · rintro ⟨_, _, F2, ⟨rfl, rfl⟩, h, rfl⟩
      simpa using h
  | cons c u ih =>
    simp only [List.cons_append, prof, Set.mem_ofPred_eq, ih]
    constructor
    · rintro ⟨T0, F0, h1, ⟨T1, F1, F2, h2, h3, rfl⟩, rfl⟩
      exact ⟨T1, _, F2, ⟨T0, F1, h1, h2, rfl⟩, h3, by rw [Set.union_assoc]⟩
    · rintro ⟨T1, _, F2, ⟨T0, F1, h1, h2, rfl⟩, h3, rfl⟩
      exact ⟨T0, _, h1, ⟨T1, F1, F2, h2, h3, rfl⟩, by rw [Set.union_assoc]⟩

private theorem prof_cong (St : Θ → Λ → Θ → Prop) (ful : Θ → M → Prop) : Cong (prof St ful) := by
  intro u u' v v' hu hv
  ext ⟨T, T', F⟩
  rw [prof_append, prof_append, hu, hv]

private theorem seg_cons (w : ℕ → Λ) {i j : ℕ} (h : i < j) :
  seg w i j = w i :: seg w (i + 1) j := by
  obtain ⟨d, rfl⟩ : ∃ d, j = i + 1 + d := ⟨j - (i + 1), by omega⟩
  have h1 : i + 1 + d - i = d + 1 := by omega
  have h2 : i + 1 + d - (i + 1) = d := by omega
  rw [seg, seg, h1, h2, List.range'_succ, List.map_cons]

private theorem prof_seg (St : Θ → Λ → Θ → Prop) (ful : Θ → M → Prop) (w : ℕ → Λ) (d : ℕ) :
    ∀ (i : ℕ) (T T' : Θ) (F : Set M), (T, T', F) ∈ prof St ful (seg w i (i + d)) ↔
      ∃ t : ℕ → Θ, t i = T ∧ t (i + d) = T' ∧
        (∀ k, i ≤ k → k < i + d → St (t k) (w k) (t (k + 1))) ∧
        F = {m | ∃ k, i ≤ k ∧ k < i + d ∧ ful (t k) m} := by
  classical
  induction d with
  | zero =>
    intro i T T' F
    rw [add_zero, seg_empty w le_rfl]
    simp only [prof, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨rfl, rfl⟩
      refine ⟨fun _ => T, rfl, rfl, fun k h1 h2 => by omega, ?_⟩
      ext m
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, false_iff]
      rintro ⟨k, h1, h2, _⟩
      omega
    · rintro ⟨t, rfl, rfl, _, rfl⟩
      refine ⟨rfl, ?_⟩
      ext m
      simp only [Set.mem_empty_iff_false, Set.mem_ofPred_eq, iff_false]
      rintro ⟨k, h1, h2, _⟩
      omega
  | succ d ih =>
    intro i T T' F
    rw [seg_cons w (by omega), show i + (d + 1) = i + 1 + d by omega]
    simp only [prof, Set.mem_ofPred_eq, ih]
    constructor
    · rintro ⟨T1, _, h1, ⟨t, rfl, rfl, h2, rfl⟩, rfl⟩
      refine ⟨Function.update t i T, by simp, by rw [Function.update_of_ne (by omega)],
        fun k h3 h4 => ?_, ?_⟩
      · rw [Function.update_of_ne (by omega : k + 1 ≠ i)]
        rcases eq_or_lt_of_le h3 with rfl | h5
        · simpa using h1
        · rw [Function.update_of_ne (by omega : k ≠ i)]
          exact h2 k h5 h4
      · ext m
        simp only [Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · rintro (h | ⟨k, h3, h4, h⟩)
          · exact ⟨i, le_rfl, by omega, by simpa using h⟩
          · exact ⟨k, by omega, h4, by rwa [Function.update_of_ne (by omega : k ≠ i)]⟩
        · rintro ⟨k, h3, h4, h⟩
          rcases eq_or_lt_of_le h3 with rfl | h5
          · exact .inl (by simpa using h)
          · exact .inr ⟨k, h5, h4, by rwa [Function.update_of_ne (by omega : k ≠ i)] at h⟩
    · rintro ⟨t, rfl, rfl, h2, rfl⟩
      refine ⟨t (i + 1), _, h2 i le_rfl (by omega), ⟨t, rfl, rfl,
        fun k h3 h4 => h2 k (by omega) h4, rfl⟩, ?_⟩
      ext m
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨k, h3, h4, h⟩
        rcases eq_or_lt_of_le h3 with rfl | h5
        · exact .inl h
        · exact .inr ⟨k, h5, h4, h⟩
      · rintro (h | ⟨k, h3, h4, h⟩)
        · exact ⟨i, le_rfl, by omega, h⟩
        · exact ⟨k, by omega, h4, h⟩

/-- Acceptance only depends on the profiles of a factorisation. -/
private theorem acc_of_fact {St : Θ → Λ → Θ → Prop} {ful : Θ → M → Prop} {I : Set Θ} {w w' : ℕ → Λ}
    {f e : Set (Θ × Θ × Set M)} (h : Fact (prof St ful) w f e) (h' : Fact (prof St ful) w' f e)
    (hw : Acc St ful I w) : Acc St ful I w' := by
  classical
  obtain ⟨s, hs, hf, he⟩ := h
  obtain ⟨s', hs', hf', he'⟩ := h'
  obtain ⟨T, hT0, hT, hTf⟩ := hw
  -- cut points, starting at zero
  let c : ℕ → ℕ := fun m => Nat.casesOn m 0 s
  let c' : ℕ → ℕ := fun m => Nat.casesOn m 0 s'
  have hcc : ∀ m, prof St ful (seg w (c m) (c (m + 1))) = prof St ful (seg w' (c' m) (c' (m
    + 1))) := by
    rintro (_ | m)
    · exact hf.trans hf'.symm
    · exact (he m).trans (he' m).symm
  have hcm : ∀ m, c m ≤ c (m + 1) := by
    rintro (_ | m)
    · exact Nat.zero_le _
    · exact (hs (Nat.lt_succ_self m)).le
  have hcm' : ∀ m, c' m ≤ c' (m + 1) := by
    rintro (_ | m)
    · exact Nat.zero_le _
    · exact (hs' (Nat.lt_succ_self m)).le
  have hseg : ∀ m, ∃ t : ℕ → Θ, t (c' m) = T (c m) ∧ t (c' (m + 1)) = T (c (m + 1)) ∧
      (∀ k, c' m ≤ k → k < c' (m + 1) → St (t k) (w' k) (t (k + 1))) ∧
      {x | ∃ k, c m ≤ k ∧ k < c (m + 1) ∧ ful (T k) x} =
        {x | ∃ k, c' m ≤ k ∧ k < c' (m + 1) ∧ ful (t k) x} := by
    intro m
    obtain ⟨d, hd⟩ : ∃ d, c (m + 1) = c m + d := ⟨_, (Nat.add_sub_cancel' (hcm m)).symm⟩
    obtain ⟨d', hd'⟩ : ∃ d, c' (m + 1) = c' m + d := ⟨_, (Nat.add_sub_cancel' (hcm' m)).symm⟩
    have h1 : (T (c m), T (c (m + 1)), {x | ∃ k, c m ≤ k ∧ k < c (m + 1) ∧ ful (T k) x}) ∈
        prof St ful (seg w (c m) (c (m + 1))) := by
      rw [hd]
      exact (prof_seg St ful w d _ _ _ _).mpr ⟨T, rfl, rfl, fun k _ _ => hT k, rfl⟩
    rw [hcc m, hd'] at h1
    obtain ⟨t, h2, h3, h4, h5⟩ := (prof_seg St ful w' d' _ _ _ _).mp h1
    exact ⟨t, h2, by rw [hd', h3], by rw [hd']; exact h4, by rw [hd']; exact h5⟩
  choose t ht1 ht2 ht3 ht4 using hseg
  have hex : ∀ i, ∃ m, i < c' (m + 1) := fun i => ⟨i + 1, (hs'.id_le (i + 1)).trans_lt' (by simp)⟩
  let x : ℕ → ℕ := fun i => Nat.find (hex i)
  have hx1 : ∀ i, i < c' (x i + 1) := fun i => Nat.find_spec (hex i)
  have hx2 : ∀ i, c' (x i) ≤ i := fun i => by
    rcases hxi : x i with _ | m
    · exact Nat.zero_le _
    · exact not_lt.mp (Nat.find_min (hex i) (show m < Nat.find (hex i) by
        change m < x i
        omega))
  have hmono : Monotone c' := monotone_nat_of_le_succ hcm'
  have hxu : ∀ i m, c' m ≤ i → i < c' (m + 1) → x i = m := fun i m h1 h2 => by
    rcases lt_trichotomy (x i) m with h | h | h
    · have := hmono (show x i + 1 ≤ m from h)
      have := hx1 i
      omega
    · exact h
    · have := hmono (show m + 1 ≤ x i from h)
      have := hx2 i
      omega
  refine ⟨fun i => t (x i) i, ?_, fun i => ?_, fun m => ?_⟩
  · -- the first position lies in the first nonempty segment
    rcases Nat.eq_zero_or_pos (s' 0) with h0 | h0
    · have h1 : x 0 = 1 := hxu 0 1 (by simp [c', h0]) (by
        change 0 < s' 1
        exact (Nat.zero_le _).trans_lt (hs' Nat.zero_lt_one))
      have h2 := ht1 1
      have h3 := ht1 0
      have h4 := ht2 0
      have e1 : c' 1 = 0 := h0
      have e2 : c' 0 = 0 := rfl
      have e3 : c 0 = 0 := rfl
      simp only [Nat.zero_add] at h4
      rw [e1] at h2 h4
      rw [e2, e3] at h3
      change t (x 0) 0 ∈ I
      rw [h1, h2, ← h4, h3]
      exact hT0
    · have h1 : x 0 = 0 := hxu 0 0 le_rfl h0
      change t (x 0) 0 ∈ I
      rw [h1]
      have h3 := ht1 0
      change t 0 0 = T 0 at h3
      rw [h3]
      exact hT0
  · have h1 := ht3 (x i) i (hx2 i) (hx1 i)
    change St (t (x i) i) (w' i) (t (x (i + 1)) (i + 1))
    rcases Nat.lt_or_ge (i + 1) (c' (x i + 1)) with h | h
    · have : x (i + 1) = x i := hxu _ _ ((hx2 i).trans (Nat.le_succ i)) h
      rw [this]
      exact h1
    · have h2 : i + 1 = c' (x i + 1) := le_antisymm (hx1 i) h
      have h3 : x (i + 1) = x i + 1 := hxu _ _ h2.ge (by
        rw [h2]
        exact hs' (Nat.lt_succ_self _))
      rw [h3]
      have h4 : t (x i + 1) (i + 1) = t (x i) (i + 1) := by
        rw [h2, ht1, ht2]
      rw [h4]
      exact h1
  · rw [frequently_atTop]
    intro a
    obtain ⟨b, hb, hfb⟩ := (frequently_atTop.mp (hTf m)) (c (a + 1))
    obtain ⟨j, hj1, hj2⟩ : ∃ j, c j ≤ b ∧ b < c (j + 1) := by
      have hex' : ∃ m, b < c (m + 1) := ⟨b + 1, (hs.id_le (b + 1)).trans_lt' (by simp)⟩
      refine ⟨Nat.find hex', ?_, Nat.find_spec hex'⟩
      rcases hxi : Nat.find hex' with _ | m
      · exact Nat.zero_le _
      · exact not_lt.mp (Nat.find_min hex' (by omega))
    have hja : a + 1 ≤ j := by
      by_contra hcon
      have := (monotone_nat_of_le_succ hcm) (show j + 1 ≤ a + 1 by omega)
      omega
    have h1 : m ∈ {x | ∃ k, c j ≤ k ∧ k < c (j + 1) ∧ ful (T k) x} := ⟨b, hj1, hj2, hfb⟩
    rw [ht4 j] at h1
    obtain ⟨k, hk1, hk2, hk3⟩ := h1
    refine ⟨k, ?_, by change ful (t (x k) k) m; rw [hxu k j hk1 hk2]; exact hk3⟩
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have : j' ≤ s' j' := hs'.id_le j'
    change s' j' ≤ k at hk1
    omega

/-- The run of a deterministic automaton. -/
private def drn {S : Type*} (s0 : S) (δ : S → Λ → S) (w : ℕ → Λ) : ℕ → S
  | 0 => s0
  | k + 1 => δ (drn s0 δ w k) (w k)

/-- The words accepted by a tableau are recognised by a finite deterministic automaton with
request-response pairs. -/
private theorem exists_det [Finite Θ] [Finite M] [Nonempty Λ] (St : Θ → Λ → Θ → Prop)
    (ful : Θ → M → Prop) (I : Set Θ) :
    ∃ (S : Type (max u₂ u₃)) (_ : Finite S) (s0 : S) (δ : S → Λ → S) (e : S → ℕ) (bad : S → Prop)
      (J : ℕ), (∀ s, e s < J) ∧ ∀ w : ℕ → Λ, Acc St ful I w ↔
        ∀ j, (∃ᶠ k in atTop, e (drn s0 δ w (k + 1)) = j ∧ bad (drn s0 δ w (k + 1))) →
          ∃ᶠ k in atTop, e (drn s0 δ w (k + 1)) < j := by
  classical
  let Mo := Set (Θ × Θ × Set M)
  let ρ : List Λ → Mo := prof St ful
  let Good : Mo → Mo → Prop := fun f e => ∃ w, Fact ρ w f e ∧ Acc St ful I w
  have instLocalAuto1 : Finite Mo := inferInstanceAs (Finite (Set _))
  obtain ⟨B, hB⟩ : ∃ B, B = Nat.card Mo + 1 := ⟨_, rfl⟩
  have hρ : Cong ρ := prof_cong St ful
  have hdet := det_correct hρ (Good := Good) (Acc St ful I)
    (fun w w' f e h h' => ⟨acc_of_fact h h', acc_of_fact h' h⟩) (fun f e => Iff.rfl)
  rw [← hB] at hdet
  obtain ⟨c0⟩ : Nonempty Λ := inferInstance
  have hcongr : ∀ (w w' : ℕ → Λ) k, (∀ i < k, w i = w' i) →
      drun ρ Good B w k = drun ρ Good B w' k := by
    intro w w' k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro h
      rw [drun, drun, ih fun i hi => h i (by omega), h k (by omega)]
  let S := {q : DState Mo // ∃ w k, q = drun ρ Good B w k}
  let δ : S → Λ → S := fun q c => ⟨dstep ρ Good B q.1 c, by
    obtain ⟨w, k, h⟩ := q.2
    refine ⟨Function.update w k c, k + 1, ?_⟩
    rw [drun, h, hcongr w (Function.update w k c) k fun i hi => by
      rw [Function.update_of_ne (by omega)], Function.update_self]⟩
  let s0 : S := ⟨([], [], B, False), fun _ => c0, 0, rfl⟩
  have hrun : ∀ w k, (drn s0 δ w k).1 = drun ρ Good B w k := by
    intro w k
    induction k with
    | zero => rfl
    | succ k ih => rw [drn, drun, ← ih]
  have hle : ∀ w k, (drun ρ Good B w k).2.2.1 ≤ B := by
    intro w k
    cases k with
    | zero => exact le_rfl
    | succ k =>
      rcases step_cases (Good :=
        Good) hρ B w k with ⟨_, _, h⟩ | ⟨a, b, i, j, hab, _, hj, _, _, h, _⟩
      · exact h.le
      · rw [h]
        have h1 : b < (lead ρ Good B w k ++ [k]).length := by
          by_contra hcon
          simp [List.getElem?_eq_none (not_lt.mp hcon)] at hj
        have h2 := lead_length (Good := Good) hρ B w k
        simp only [List.length_append, List.length_singleton] at h1
        omega
  have hfin : Finite S := by
    have f1 : {l : List Mo | l.length ≤ B}.Finite := List.finite_length_le Mo B
    have f2 : {L : List (List Mo) | L.length ≤ B ∧ ∀ l ∈ L, l.length ≤ B}.Finite := by
      have instLocalAuto2 : Finite {l : List Mo | l.length ≤ B} := f1
      refine ((List.finite_length_le {l : List Mo | l.length ≤ B} B).image
        (List.map Subtype.val)).subset ?_
      rintro L ⟨h1, h2⟩
      exact ⟨L.attach.map fun l => ⟨l.1, h2 l.1 l.2⟩,
        by change (List.map _ _).length ≤ B; simpa using h1, by simp⟩
    refine Set.Finite.to_subtype (s := {q : DState Mo | ∃ w k, q = drun ρ Good B w k}) ?_
    refine Set.Finite.subset (f1.prod (f2.prod ((Set.finite_Iic B).prod
      (Set.finite_univ (α := Prop))))) ?_
    rintro _ ⟨w, k, rfl⟩
    obtain ⟨h1, h2⟩ := drun_eq (Good := Good) hρ B w k
    have h3 := lead_length (Good := Good) hρ B w k
    refine ⟨?_, ⟨?_, ?_⟩, hle w k, trivial⟩
    · simp only [Set.mem_ofPred_eq, h1, List.length_map]
      omega
    · rw [h2, List.length_map]
      omega
    · intro l hl
      rw [h2] at hl
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      rw [List.length_map]
      omega
  refine ⟨S, hfin, s0, δ, fun q => q.1.2.2.1, fun q => q.1.2.2.2, B + 1, ?_, fun w => ?_⟩
  · rintro ⟨_, w, k, rfl⟩
    exact Nat.lt_succ_iff.mpr (hle w k)
  · simp only [hrun]
    exact hdet w

end TableauAutomaton

section Product

open Filter

variable {U L Θ M N E : Type*}

/-- The demand of a tableau edge: one unit for each eventuality, and the given data demand. -/
private def ppre (pre : N → ℕ) : M ⊕ N → ℕ := Sum.elim (fun _ => 1) pre

open scoped Classical in
/-- The supply of a tableau edge: fulfilled eventualities are refilled. -/
private noncomputable def ppost (ful : M → Prop) (post : N → ℕ∞) : M ⊕ N → ℕ∞ :=
  Sum.elim (fun m => if ful m then ⊤ else 0) post

/-- An infinite accepted run of the product, with credits that are finally sufficient. -/
private def Run (src tgt : E → U) (lab : E → L) (pre : E → N → ℕ) (post : E → N → ℕ∞)
    (St : Θ → L → Θ → Prop) (ful : Θ → M → Prop) (x : U × Θ) : Prop :=
  ∃ (e : ℕ → E) (T : ℕ → Θ), (src (e 0), T 0) = x ∧
    (∀ i, tgt (e i) = src (e (i + 1)) ∧ St (T i) (lab (e i)) (T (i + 1))) ∧
    (∀ m, ∃ᶠ i in atTop, ful (T i) m) ∧
    ∃ c : ℕ → N → ℕ, ∀ᶠ i in atTop, ∀ n, (c (i + 1) n : ℕ∞) + pre (e i) n ≤ c i n + post (e i) n

private theorem run_cons {src tgt : E → U} {lab : E → L} {pre : E → N → ℕ} {post : E → N → ℕ∞}
    {St : Θ → L → Θ → Prop} {ful : Θ → M → Prop} {e0 : E} {T0 T1 : Θ}
    (h : Run src tgt lab pre post St ful (tgt e0, T1)) (h0 : St T0 (lab e0) T1) :
    Run src tgt lab pre post St ful (src e0, T0) := by
  obtain ⟨e, T, h1, h2, h3, c, h4⟩ := h
  simp only [Prod.mk.injEq] at h1
  refine ⟨fun i => Nat.casesOn i e0 e, fun i => Nat.casesOn i T0 T, rfl, ?_, fun m => ?_,
    fun i => Nat.casesOn i 0 c, ?_⟩
  · rintro (_ | i)
    · exact ⟨h1.1.symm, by rw [← h1.2] at h0; exact h0⟩
    · exact h2 i
  · rw [frequently_atTop]
    intro a
    obtain ⟨b, hb, h⟩ := (frequently_atTop.mp (h3 m)) a
    exact ⟨b + 1, by omega, h⟩
  · obtain ⟨a, ha⟩ := eventually_atTop.mp h4
    refine eventually_atTop.mpr ⟨a + 1, ?_⟩
    rintro (_ | i) hi
    · omega
    · exact ha i (by omega)

/-- Either the reachable product has ranks, or it has an accepted run from an initial state. -/
private theorem ranks_or_run [Finite U] [Finite Θ] [Finite E] [Fintype M] [Fintype N]
    (src tgt : E → U) (lab : E → L) (pre : E → N → ℕ) (post : E → N → ℕ∞)
    (St : Θ → L → Θ → Prop) (ful : Θ → M → Prop) (I : Set (U × Θ)) :
    (∃ x ∈ I, Run src tgt lab pre post St ful x) ∨
    ∃ (Rch : Set (U × Θ)) (R : List ((U × Θ → M ⊕ N → ℕ) × (U × Θ → ℕ))), I ⊆ Rch ∧
      ∀ e T T', (src e, T) ∈ Rch → St T (lab e) T' → (tgt e, T') ∈ Rch ∧
        LexO R (src e, T) (ppre (pre e)) (ppost (ful T) (post e)) (tgt e, T') := by
  classical
  have := Fintype.ofFinite U
  have := Fintype.ofFinite Θ
  let S : U × Θ → U × Θ → Prop := fun x y => ∃ e, src e = x.1 ∧ tgt e = y.1 ∧ St x.2 (lab e) y.2
  let Rch : Set (U × Θ) := {y | ∃ x ∈ I, Relation.ReflTransGen S x y}
  let EE := {p : E × Θ × Θ // St p.2.1 (lab p.1) p.2.2 ∧ (src p.1, p.2.1) ∈ Rch}
  have instLocalAuto3 : Finite EE := inferInstance
  have := Fintype.ofFinite EE
  rcases ranks_or_credit (V := U × Θ) (fun p : EE => (src p.1.1, p.1.2.1))
    (fun p : EE => (tgt p.1.1, p.1.2.2)) (fun p : EE => ppre (M := M) (pre p.1.1))
    (fun p : EE => ppost (ful p.1.2.1) (post p.1.1)) Finset.univ with ⟨R, hR⟩ | ⟨T, ⟨p0, hp0⟩, hT⟩
  · right
    refine ⟨Rch, R, fun x hx => ⟨x, hx, .refl⟩, fun e T T' hr hs => ⟨?_, ?_⟩⟩
    · obtain ⟨x, hx, h⟩ := hr
      exact ⟨x, hx, h.tail ⟨e, rfl, rfl, hs⟩⟩
    · exact hR ⟨(e, T, T'), hs, hr⟩ (Finset.mem_univ _)
  · left
    have key : ∃ x ∈ Rch, Run src tgt lab pre post St ful x := by
      have instLocalAuto4 : Nonempty EE := (hT p0 hp0).nonempty
      choose! e he1 he2 c' hc' hcr using hT
      let sq : ℕ → T := fun i => Nat.rec ⟨p0, hp0⟩ (fun _ p =>
        ⟨((fun p : EE => (tgt p.1.1, p.1.2.2)) (e p.1), c' p.1), hc' p.1 p.2⟩) i
      have hsq : ∀ i, (sq (i + 1)).1 =
          ((fun p : EE => (tgt p.1.1, p.1.2.2)) (e (sq i).1), c' (sq i).1) := fun i => rfl
      have hsr : ∀ i, (src (e (sq i).1).1.1, (e (sq i).1).1.2.1) = (sq i).1.1 :=
        fun i => he2 _ (sq i).2
      have hsr' : ∀ i, (tgt (e (sq i).1).1.1, (e (sq i).1).1.2.2) =
          (src (e (sq (i + 1)).1).1.1, (e (sq (i + 1)).1).1.2.1) := fun i => by
        rw [hsr (i + 1), hsq]
      have hcc : ∀ i n, ((sq (i + 1)).1.2 n : ℕ∞) + ppre (M := M) (pre (e (sq i).1).1.1) n ≤
          (sq i).1.2 n + ppost (ful (e (sq i).1).1.2.1) (post (e (sq i).1).1.1) n :=
        fun i n => hcr _ (sq i).2 n
      refine ⟨_, (e (sq 0).1).2.2, fun i => (e (sq i).1).1.1, fun i => (e (sq i).1).1.2.1, rfl,
        fun i => ⟨congrArg Prod.fst (hsr' i), ?_⟩, fun m => ?_, fun i n => (sq i).1.2 (.inr n),
        .of_forall fun i n => hcc i (.inr n)⟩
      · have h1 := (e (sq i).1).2.1
        have h2 := congrArg Prod.snd (hsr' i)
        simp only at h2
        rw [h2] at h1
        exact h1
      · by_contra hcon
        obtain ⟨a, ha⟩ := eventually_atTop.mp (not_frequently.mp hcon)
        have h1 : ∀ k, (sq (a + k)).1.2 (.inl m) + k ≤ (sq a).1.2 (.inl m) := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            have h2 := hcc (a + k) (.inl m)
            simp only [ppre, ppost, Sum.elim_inl, ite_eq_right (ha (a + k) (by omega)),
              add_zero] at h2
            norm_cast at h2
            change (sq (a + k + 1)).1.2 (.inl m) + (k + 1) ≤ _
            omega
        have := h1 ((sq a).1.2 (.inl m) + 1)
        omega
    obtain ⟨y, ⟨x, hx, hxy⟩, hy⟩ := key
    have hall : ∀ z, Relation.ReflTransGen S z y → Run src tgt lab pre post St ful z := by
      intro z hz
      induction hz using Relation.ReflTransGen.head_induction_on with
      | refl => exact hy
      | head h _ ih =>
        obtain ⟨e, h1, h2, h3⟩ := h
        rename_i a b _
        have h4 : Run src tgt lab pre post St ful (tgt e, b.2) := by rw [h2]; exact ih
        have h5 := run_cons h4 h3
        rwa [h1] at h5
    exact ⟨x, hx, hall x hxy⟩

end Product

section EnvRanks

variable {Q A N : Type*}

private theorem lexO_extend {U V N : Type*} [Fintype N] {f : U → V} (hf : Function.Injective f)
    (R : List ((U → N → ℕ) × (U → ℕ))) (x y : U) (p : N → ℕ) (q : N → ℕ∞) :
    LexO (R.map fun r => (Function.extend f r.1 0, Function.extend f r.2 0)) (f x) p q (f y) ↔
      LexO R x p q y := by
  induction R with
  | nil => simp [LexO]
  | cons r R ih => simp [LexO, TightO, hf.extend_apply, ih]

/-- If no budgets make the start winning, then the environment has a positional strategy on the
truncated positions with lexicographic ranks. -/
private theorem env_ranks [Finite Q] [Finite A] [Nonempty A] [Fintype N] (O : Q → A → Set (Opt Q N))
    (hfin : ∀ q a, (O q a).Finite) (W : ℕ) (hW : ∀ q a, ∀ o ∈ O q a, ∀ n, o.2.1 n ≤ W)
    (q0 : Q) (S0 : Set N) [DecidablePred (· ∈ S0)]
    (h0 : ∀ β : N → ℕ, (∀ n ∉ S0, β n = 0) → ¬Win O q0 β) :
    ∃ B, W < B ∧ ∃ (Vs : Set (Q × (N → ℕ))) (τ : Q × (N → ℕ) → A)
      (R : List ((Q × (N → ℕ) → N → ℕ) × (Q × (N → ℕ) → ℕ))),
      (q0, fun n => if n ∈ S0 then B else 0) ∈ Vs ∧ (∀ p ∈ Vs, ∀ n, p.2 n ≤ B) ∧
      ∀ p ∈ Vs, ∀ o ∈ O p.1 (τ p), (∀ n, o.2.1 n ≤ p.2 n) →
        (o.1, fun n => nv B (p.2 n) (o.2.1 n) (o.2.2 n)) ∈ Vs ∧
        LexO R p (fun n => if p.2 n = B then o.2.1 n else 0)
          (fun n => if p.2 n = B then o.2.2 n else ⊤)
          (o.1, fun n => nv B (p.2 n) (o.2.1 n) (o.2.2 n)) := by
  classical
  have := Fintype.ofFinite Q
  have := Fintype.ofFinite A
  obtain ⟨B0, hB0⟩ := exists_trunc O
  obtain ⟨B, hB⟩ : ∃ B, B = B0 + W + 1 := ⟨_, rfl⟩
  have hBt := hB0 B (by omega)
  let U := {x : Q × (N → Fin (B + 1)) // ¬Win O x.1 fun n => (x.2 n : ℕ)}
  let val : U → Q × (N → ℕ) := fun x => (x.1.1, fun n => (x.1.2 n : ℕ))
  have hval : Function.Injective val := by
    rintro ⟨⟨q, u⟩, hx⟩ ⟨⟨q', u'⟩, hy⟩ h
    simp only [val, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : u = u' := funext fun n => Fin.ext (congrFun h n)
    subst this
    rfl
  have hle : ∀ (x : U) n, (val x).2 n ≤ B := fun x n => Nat.lt_succ_iff.mp (x.1.2 n).2
  have mkU : ∀ (q : Q) (u : N → ℕ), (∀ n, u n ≤ B) → ¬Win O q u → ∃ x : U, val x = (q, u) :=
    fun q u h h' => ⟨⟨(q, fun n => ⟨u n, Nat.lt_succ_iff.mpr (h n)⟩), h'⟩, rfl⟩
  have hnw : ∀ x : U, ¬Win O (val x).1 (val x).2 := fun x => x.2
  let OO : Set (Opt Q N) := ⋃ q, ⋃ a, O q a
  have hOO : OO.Finite := Set.finite_iUnion fun q => Set.finite_iUnion fun a => hfin q a
  have instLocalAuto5 : Finite OO := hOO
  let nx : (N → ℕ) → Opt Q N → Q × (N → ℕ) :=
    fun u o => (o.1, fun n => nv B (u n) (o.2.1 n) (o.2.2 n))
  let E := {e : U × A × OO × U // e.2.2.1.1 ∈ O (val e.1).1 e.2.1 ∧
    (∀ n, e.2.2.1.1.2.1 n ≤ (val e.1).2 n) ∧ val e.2.2.2 = nx (val e.1).2 e.2.2.1.1}
  have instLocalAuto6 : Finite E := inferInstance
  have := Fintype.ofFinite E
  let src : E → U := fun e => e.1.1
  let lt : E → A := fun e => e.1.2.1
  let op : E → Opt Q N := fun e => e.1.2.2.1.1
  let tgt : E → U := fun e => e.1.2.2.2
  let pre : E → N → ℕ := fun e n => if (val (src e)).2 n = B then (op e).2.1 n else 0
  let post : E → N → ℕ∞ := fun e n => if (val (src e)).2 n = B then (op e).2.2 n else ⊤
  let C : U → Finset A := fun x => Finset.univ.filter fun a => ∀ o ∈ O (val x).1 a,
    (∀ n, o.2.1 n ≤ (val x).2 n) → ¬Win O (nx (val x).2 o).1 (nx (val x).2 o).2
  have hsat : ∀ (x : U) (v : N → ℕ), (∀ n, v n = (val x).2 n ∨ (val x).2 n = B ∧ B ≤ v n) →
      ¬Win O (val x).1 v := fun x v hv hw => by
    refine hnw x ?_
    have h1 := hBt _ _ hw
    have h2 : (fun n => min (v n) B) = (val x).2 := funext fun n => by
      have h3 := hle x n
      rcases hv n with h | ⟨h, h'⟩ <;> omega
    rwa [h2] at h1
  have hC : ∀ x, (C x).Nonempty := by
    intro x
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have h1 : ∀ a, ∃ o ∈ O (val x).1 a, (∀ n, o.2.1 n ≤ (val x).2 n) ∧
        Win O (nx (val x).2 o).1 (nx (val x).2 o).2 := fun a => by
      have : a ∉ C x := by simp [hcon]
      simpa [C] using this
    refine hsat x (fun n => if (val x).2 n = B then B + W else (val x).2 n) (fun n => ?_)
      (win_of_ind {((val x).1, fun n => if (val x).2 n = B then B + W else (val x).2 n)} ?_ _ rfl)
    · by_cases h : (val x).2 n = B
      · right
        simp [h]
      · left
        simp [h]
    · rintro _ rfl a
      obtain ⟨o, ho, hp, hw⟩ := h1 a
      refine ⟨o, ho, fun n => (hp n).trans ?_, _, .inr hw, fun n => ?_⟩
      · dsimp only
        split_ifs with h
        · omega
        · exact le_rfl
      · dsimp only [nx]
        split_ifs with h
        · rw [nv, ite_eq_left h]
          have := hW _ _ o ho n
          refine le_trans ?_ le_self_add
          exact_mod_cast (by omega : B ≤ B + W - o.2.1 n)
        · rw [nv_coe h]
          exact min_le_right _ _
  by_cases hall : ∀ τ : U → A, (∀ x, τ x ∈ C x) →
      ∃ T, Credit src tgt pre post (Finset.univ.filter fun e => lt e = τ (src e)) T
  · exfalso
    obtain ⟨T, hT, h⟩ := split_credit src tgt lt pre post _ C le_rfl hC hall
    let Z : U → Finset N := fun x => Finset.univ.filter fun n => (val x).2 n = B
    have hbd : BddAbove ((fun p : U × (N → ℕ) => (Z p.1).card) '' T) :=
      ⟨Fintype.card N, by rintro _ ⟨p, _, rfl⟩; exact Finset.card_le_univ _⟩
    obtain ⟨p0, hp0, hmax⟩ := Nat.sSup_mem (hT.image _) hbd
    have hmax' : ∀ p ∈ T, (Z p.1).card ≤ (Z p0.1).card := fun p hp => by
      simp only at hmax
      rw [hmax]
      exact le_csSup hbd ⟨p, hp, rfl⟩
    let ev : U × (N → ℕ) → N → ℕ := fun p n =>
      if (val p.1).2 n = B then p.2 n + W + B else (val p.1).2 n
    refine hsat p0.1 (ev p0) (fun n => ?_) (win_of_ind
      {r | ∃ p ∈ T, (Z p.1).card = (Z p0.1).card ∧ r = ((val p.1).1, ev p)} ?_ ((val p0.1).1, ev p0)
      ⟨p0, hp0, rfl, rfl⟩)
    · by_cases h : (val p0.1).2 n = B
      · right
        simp only [ev, h, ite_true, true_and]
        omega
      · left
        simp [ev, h]
    · rintro _ ⟨⟨x, c⟩, hp, hz, rfl⟩ a
      by_cases ha : a ∈ C x
      · obtain ⟨e, rfl, rfl, c', hc', hcr⟩ := h _ hp a ha
        obtain ⟨he1, he2, he3⟩ := e.2
        have hsub : Z (src e) ⊆ Z (tgt e) := fun n hn => by
          simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
          change (val e.1.2.2.2).2 n = B
          rw [he3]
          exact ite_eq_left hn
        have hZ : Z (src e) = Z (tgt e) := Finset.eq_of_subset_of_card_le hsub
          (by rw [show (Z (src e)).card = _ from hz]; exact hmax' _ hc')
        have hZn : ∀ n, (val (src e)).2 n = B ↔ (val (tgt e)).2 n = B := fun n => by
          have := Finset.ext_iff.mp hZ n
          simpa [Z] using this
        have hq : (val (tgt e)).1 = (op e).1 := congrArg Prod.fst he3
        refine ⟨op e, he1, fun n => (he2 n).trans ?_, ev (tgt e, c'), .inl ⟨(tgt e, c'), hc',
          (congrArg Finset.card hZ).symm.trans hz, by rw [hq]⟩, fun n => ?_⟩
        · change (val (src e)).2 n ≤ ev (src e, c) n
          simp only [ev]
          split_ifs with h'
          · omega
          · exact le_rfl
        · have h1 := hcr n
          simp only [ev]
          by_cases h' : (val (src e)).2 n = B
          · simp only [pre, post, ite_eq_left h'] at h1
            rw [ite_eq_left ((hZn n).mp h'), ite_eq_left h']
            have h2 := hW _ _ _ he1 n
            change (op e).2.1 n ≤ W at h2
            rcases eq_or_ne ((op e).2.2 n) ⊤ with h3 | h3
            · rw [h3]
              simp
            · obtain ⟨z, hz'⟩ := ENat.ne_top_iff_exists.mp h3
              rw [← hz'] at h1 ⊢
              norm_cast at h1 ⊢
              omega
          · rw [ite_eq_right (fun h'' => h' ((hZn n).mpr h'')), ite_eq_right h']
            have h2 : (val (tgt e)).2 n = nv B ((val (src e)).2 n) ((op e).2.1 n) ((op e).2.2 n) :=
              congrFun (congrArg Prod.snd he3) n
            rw [h2, nv_coe h']
            exact min_le_right _ _
      · have : ∃ o ∈ O (val x).1 a, (∀ n, o.2.1 n ≤ (val x).2 n) ∧
            Win O (nx (val x).2 o).1 (nx (val x).2 o).2 := by simpa [C] using ha
        obtain ⟨o, ho, hp', hw⟩ := this
        refine ⟨o, ho, fun n => (hp' n).trans ?_, _, .inr hw, fun n => ?_⟩
        · simp only [ev]
          split_ifs with h'
          · omega
          · exact le_rfl
        · simp only [ev, nx]
          split_ifs with h'
          · rw [nv, ite_eq_left h']
            have := hW _ _ o ho n
            refine le_trans ?_ le_self_add
            exact_mod_cast (by omega : B ≤ c n + W + B - o.2.1 n)
          · rw [nv_coe h']
            exact min_le_right _ _
  · push Not at hall
    obtain ⟨τ, hτ, hno⟩ := hall
    obtain ⟨R, hR⟩ := (ranks_or_credit src tgt pre post
      (Finset.univ.filter fun e => lt e = τ (src e))).resolve_right fun ⟨T, hT⟩ => hno T hT
    refine ⟨B, by omega, Set.range val, Function.extend val τ fun _ => Classical.arbitrary A,
      R.map fun r => (Function.extend val r.1 0, Function.extend val r.2 0), ?_, ?_, ?_⟩
    · exact mkU _ _ (fun n => by split_ifs <;> omega) fun hw =>
        h0 _ (fun n hn => by simp [hn]) hw
    · rintro _ ⟨x, rfl⟩ n
      exact hle x n
    · rintro _ ⟨x, rfl⟩ o ho hp
      rw [hval.extend_apply] at ho
      have h1 := (Finset.mem_filter.mp (hτ x)).2 o ho hp
      obtain ⟨y, hy⟩ := mkU _ _ (fun n => nv_le B _ _ _) h1
      refine ⟨⟨y, hy⟩, ?_⟩
      let e : E := ⟨(x, τ x, ⟨o, Set.mem_iUnion.mpr ⟨_, Set.mem_iUnion.mpr ⟨_, ho⟩⟩⟩, y), ho,
        hp, hy⟩
      have h2 := hR e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      have h3 := (lexO_extend hval R _ _ _ _).mpr h2
      change LexO _ (val x) _ _ (val y) at h3
      rw [hy] at h3
      exact h3

end EnvRanks

section TypeDigits

private theorem dg_add_lo {K b c i : ℕ} (hi : i < K) : dg 2 (b + 2 ^ K * c) i = dg 2 b i := by
  obtain ⟨e, rfl⟩ : ∃ e, K = i + 1 + e := ⟨K - (i + 1), by omega⟩
  have : 2 ^ (i + 1 + e) * c = 2 ^ i * (2 * (2 ^ e * c)) := by ring
  rw [dg, this, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left, dg]

private theorem dg_add_hi {K b c i : ℕ} (hb : b < 2 ^ K) (hi : K ≤ i) :
    dg 2 (b + 2 ^ K * c) i = dg 2 c (i - K) := by
  obtain ⟨e, rfl⟩ : ∃ e, i = K + e := ⟨i - K, by omega⟩
  rw [dg, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hb, zero_add, Nat.add_sub_cancel_left, dg]

private theorem dg_mod {K t i : ℕ} (hi : i < K) : dg 2 (t % 2 ^ K) i = dg 2 t i := by
  conv_rhs => rw [← Nat.mod_add_div t (2 ^ K)]
  exact (dg_add_lo hi).symm

private theorem dg_zero (b i : ℕ) : dg b 0 i = 0 := by simp [dg]

private theorem mod_eq_zero_iff {K t : ℕ} : t % 2 ^ K = 0 ↔ ∀ i < K, dg 2 t i = 0 := by
  constructor
  · intro h i hi
    rw [← dg_mod hi, h, dg_zero]
  · intro h
    refine dg_ext (by omega) K (Nat.mod_lt _ (by positivity)) (by positivity) fun i hi => ?_
    rw [dg_mod hi, h i hi, dg_zero]

end TypeDigits

section Data

variable (K : ℕ)

/-- The number of value types. -/
private def Nt : ℕ := 2 ^ ((K + 2) * K)

/-- A type without occurrences in the current window. -/
private def inert (t : ℕ) : Prop := t % 2 ^ ((K + 1) * K) = 0

private instance instDecidableInert (t : ℕ) :
  Decidable (inert K t) := inferInstanceAs (Decidable (_ = _))

/-- The type of a value one round later. -/
private def nx (t : ℕ) : ℕ := mk 2 ((K + 2) * K) fun i => if i < K then 0 else
  if i < (K + 1) * K then dg 2 t (i - K) else
    if dg 2 t i = 1 ∨ dg 2 t (i - (K + 1) * K) = 1 then 1 else 0

/-- Forget the occurrences in the current round. -/
private def st (t : ℕ) : ℕ := t / 2 ^ K * 2 ^ K

/-- The type of the value chosen for variable `k` in a move. -/
private def tau (s k : ℕ) : ℕ := dg (Nt K) s k

/-- The variable `k` is the first one with its value. -/
private def rep (s k : ℕ) : Prop := ∀ j < k, dg 2 (tau K s k) j = 0

private instance instDecidableRep (s k : ℕ) : Decidable (rep K s k) :=
  inferInstanceAs (Decidable (∀ j < k, _ = _))

/-- The number of values of type `t` used by a move. -/
private def us (s t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, if rep K s k ∧ st K (tau K s k) = t then 1 else 0

/-- The number of used values with type `t` after the move. -/
private def rp (s t : ℕ) : ℕ :=
  ∑ k ∈ Finset.range K, if rep K s k ∧ nx K (tau K s k) = t then 1 else 0

/-- The values that get type `t'` without being untouched values of an inert type. -/
private def ad (c : ℕ → ℕ) (s t' : ℕ) : ℕ := rp K s t' +
  ∑ t ∈ Finset.range (Nt K), if t ≠ 0 ∧ ¬inert K t ∧ nx K t = t' then c t - us K s t else 0

/-- The counts of the types after a move. -/
private def up (c : ℕ → ℕ) (s t' : ℕ) :
  ℕ := (if inert K t' then c t' - us K s t' else 0) + ad K c s t'

/-- The types in a move are consistent with each other. -/
private def wf (s : ℕ) : Prop := ∀ k < K, dg 2 (tau K s k) k = 1 ∧
  ∀ j < K, dg 2 (tau K s k) j = 1 → tau K s j = tau K s k

variable {K}

private theorem Nt_pos : 0 < Nt K := by unfold Nt; positivity

private theorem tau_lt (s k : ℕ) : tau K s k < Nt K := dg_lt Nt_pos _ _

private theorem nx_lt (t : ℕ) : nx K t < Nt K := mk_lt _ fun i _ => by
  have := dg_lt (b := 2) (by omega) t (i - K)
  split_ifs <;> omega

private theorem dg_nx (t : ℕ) {i : ℕ} (hi : i < (K + 2) * K) :
  dg 2 (nx K t) i = if i < K then 0 else
    if i < (K + 1) * K then dg 2 t (i - K) else
      if dg 2 t i = 1 ∨ dg 2 t (i - (K + 1) * K) = 1 then 1 else 0 :=
  dg_mk _ (fun i _ => by
    have := dg_lt (b := 2) (by omega) t (i - K)
    split_ifs <;> omega) hi

private theorem K_le : K ≤ (K + 1) * K := by nlinarith

private theorem K1_le : (K + 1) * K ≤ (K + 2) * K := by nlinarith

private theorem nx_mod (t : ℕ) : nx K t % 2 ^ K = 0 := mod_eq_zero_iff.mpr fun i hi => by
  rw [dg_nx t (by have := K_le (K := K); have := K1_le (K := K); omega), ite_eq_left hi]

private theorem nx_zero : nx K 0 = 0 := by
  refine dg_ext (by omega) _ (nx_lt 0) (Nt_pos (K := K)) fun i hi => ?_
  rw [dg_nx 0 hi]
  simp [dg_zero]

private theorem nx_inert {t : ℕ} (ht : t < Nt K) (h : inert K t) : nx K t = t := by
  have h0 := mod_eq_zero_iff.mp h
  refine dg_ext (by omega) _ (nx_lt t) ht fun i hi => ?_
  rw [dg_nx t hi]
  have h1 := K_le (K := K)
  split_ifs with h2 h3 h4
  · exact (h0 i (by omega)).symm
  · rw [h0 i h3, h0 _ (by omega)]
  · rcases h4 with h4 | h4
    · exact h4.symm
    · have h5 : (K + 2) * K = (K + 1) * K + K := by ring
      rw [h0 _ (by omega)] at h4
      omega
  · have := dg_two t i
    tauto

variable {D : Type*}

/-- The full type of a value, once the row `r` of the current round is known. -/
private noncomputable def ft (K : ℕ) (g : D → ℕ) (r : ℕ → D) (v : D) :
  ℕ := g v + bs K fun k => r k = v

/-- The types after the round. -/
private noncomputable def gx (K : ℕ) (g : D → ℕ) (r : ℕ → D) (v : D) : ℕ := nx K (ft K g r v)

/-- The abstract move of a row. -/
private noncomputable def mv (K : ℕ) (g : D → ℕ) (r : ℕ → D) :
  ℕ := mk (Nt K) K fun k => ft K g r (r k)

/-- Cardinality of the fiber `{v | g v = t}` via `Set.ncard` (returning `0` on infinite fibers;
type `0` has infinitely many available values and is handled separately). -/
private noncomputable def cnt (g : D → ℕ) (t : ℕ) : ℕ := Set.ncard {v | g v = t}

/-- Types of values between rounds. -/
private def Gd (K : ℕ) (g : D → ℕ) :
  Prop := (∀ v, g v < Nt K ∧ g v % 2 ^ K = 0) ∧ {v | g v ≠ 0}.Finite

variable {g : D → ℕ} {r : ℕ → D}

private theorem ft_eq (hg : Gd K g) (v : D) :
    ft K g r v = (bs K fun k => r k = v) + 2 ^ K * (g v / 2 ^ K) := by
  have := Nat.div_add_mod (g v) (2 ^ K)
  rw [(hg.1 v).2, add_zero] at this
  rw [this, ft, add_comm]

private theorem dg_ft_lo (hg : Gd K g) (v : D) {k : ℕ} (hk : k < K) :
    dg 2 (ft K g r v) k = 1 ↔ r k = v := by
  rw [ft_eq hg, dg_add_lo hk, dg_bs hk]

private theorem dg_ft_hi (hg : Gd K g) (v : D) {i : ℕ} (hi : K ≤ i) :
    dg 2 (ft K g r v) i = dg 2 (g v) i := by
  have := Nat.div_add_mod (g v) (2 ^ K)
  rw [(hg.1 v).2, add_comm] at this
  rw [ft_eq hg, dg_add_hi (bs_lt _ _) hi]
  conv_rhs => rw [← this, dg_add_hi (by positivity) hi]

private theorem ft_lt (hg : Gd K g) (v : D) : ft K g r v < Nt K := by
  have h1 := (hg.1 v).1
  have h2 := bs_lt K fun k => r k = v
  have h3 := Nat.div_add_mod (g v) (2 ^ K)
  rw [(hg.1 v).2, add_zero] at h3
  have h4 : Nt K = 2 ^ K * 2 ^ ((K + 1) * K) := by
    rw [Nt, ← pow_add]
    congr 1
    ring
  rw [ft_eq hg]
  rw [h4] at h1 ⊢
  have h5 : g v / 2 ^ K < 2 ^ ((K + 1) * K) := Nat.div_lt_of_lt_mul h1
  calc _ < 2 ^ K + 2 ^ K * (g v / 2 ^ K) := by omega
    _ = 2 ^ K * (g v / 2 ^ K + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h5

private theorem st_ft (hg : Gd K g) (v : D) : st K (ft K g r v) = g v := by
  have h3 := Nat.div_add_mod (g v) (2 ^ K)
  rw [(hg.1 v).2, add_zero] at h3
  rw [st, ft_eq hg, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (bs_lt _ _),
    zero_add, mul_comm, h3]

private theorem tau_mv (hg : Gd K g) {k : ℕ} (hk : k < K) : tau K (mv K g r) k = ft K g r (r k) :=
  dg_mk K (fun k _ => ft_lt hg (r k)) hk

private theorem mv_lt (hg : Gd K g) : mv K g r < Nt K ^ K := mk_lt K fun k _ => ft_lt hg (r k)

private theorem rep_mv (hg : Gd K g) {k : ℕ} (hk : k < K) :
  rep K (mv K g r) k ↔ ∀ j < k, r j ≠ r k := by
  simp only [rep, tau_mv hg hk]
  refine forall₂_congr fun j hj => ?_
  have h1 := dg_ft_lo (r := r) hg (r k) (hj.trans hk)
  have h2 := dg_two (ft K g r (r k)) j
  rw [ne_eq, ← h1]
  omega

private theorem wf_mv (hg : Gd K g) : wf K (mv K g r) := fun k hk => by
  rw [tau_mv hg hk]
  refine ⟨(dg_ft_lo hg _ hk).mpr rfl, fun j hj h => ?_⟩
  rw [tau_mv hg hj, (dg_ft_lo hg _ hj).mp h]

open scoped Classical in
private theorem sum_rep (r : ℕ → D) (P : D → Prop) (K : ℕ) :
    (∑ k ∈ Finset.range K, if (∀ j < k, r j ≠ r k) ∧ P (r k) then 1 else 0) =
      (((Finset.range K).image r).filter P).card := by
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  refine Finset.card_bij (fun k _ => r k) ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hk ⊢
    exact ⟨⟨k, hk.1, rfl⟩, hk.2.2⟩
  · intro k hk k' hk' he
    simp only [Finset.mem_filter] at hk hk'
    rcases lt_trichotomy k k' with h | h | h
    · exact absurd he (hk'.2.1 k h)
    · exact h
    · exact absurd he.symm (hk.2.1 k' h)
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image] at hv
    have hex := hv.1
    refine ⟨Nat.find hex, ?_, (Nat.find_spec hex).2⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨(Nat.find_spec hex).1, fun j hj he => ?_, by rw [(Nat.find_spec hex).2]; exact hv.2⟩
    exact Nat.find_min hex hj ⟨hj.trans (Nat.find_spec hex).1, he.trans (Nat.find_spec hex).2⟩

open scoped Classical in
private theorem us_mv (hg : Gd K g) (t : ℕ) :
    us K (mv K g r) t = (((Finset.range K).image r).filter fun v => g v = t).card := by
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    ((sum_rep r (fun v => g v = t) K).trans (by congr))
  have hk := Finset.mem_range.mp hk
  have e : (rep K (mv K g r) k ∧ st K (tau K (mv K g r) k) = t) ↔
      ((∀ j < k, r j ≠ r k) ∧ g (r k) = t) := by
    rw [rep_mv hg hk, tau_mv hg hk, st_ft hg]
  by_cases h : (rep K (mv K g r) k ∧ st K (tau K (mv K g r) k) = t)
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.mpr h')]

open scoped Classical in
private theorem rp_mv (hg : Gd K g) (t : ℕ) :
    rp K (mv K g r) t = (((Finset.range K).image r).filter fun v => gx K g r v = t).card := by
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    ((sum_rep r (fun v => gx K g r v = t) K).trans (by congr))
  have hk := Finset.mem_range.mp hk
  have e : (rep K (mv K g r) k ∧ nx K (tau K (mv K g r) k) = t) ↔
      ((∀ j < k, r j ≠ r k) ∧ gx K g r (r k) = t) := by
    rw [rep_mv hg hk, tau_mv hg hk, gx]
  by_cases h : (rep K (mv K g r) k ∧ nx K (tau K (mv K g r) k) = t)
  · rw [ite_eq_left h, ite_eq_left (e.mp h)]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (e.mpr h')]

private theorem ft_untouched {v : D} (hv : ∀ k < K, r k ≠ v) : ft K g r v = g v := by
  have : (bs K fun k => r k = v) = 0 := by
    refine dg_ext (by omega) K (bs_lt _ _) (by positivity) fun i hi => ?_
    have h1 := dg_bs (P := fun k => r k = v) hi
    have h2 := dg_two (bs K fun k => r k = v) i
    have h3 := hv i hi
    rw [dg_zero]
    tauto
  rw [ft, this, add_zero]

private theorem gd_gx (hg : Gd K g) : Gd K (gx K g r) := by
  classical
  refine ⟨fun v => ⟨nx_lt _, nx_mod _⟩, (hg.2.union ((Finset.range K).image r).finite_toSet).subset
    fun v hv => ?_⟩
  by_contra hcon
  simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.coe_range,
    Set.mem_Iio, not_or, not_not, not_exists, not_and] at hcon
  exact hv (by rw [gx, ft_untouched hcon.2, hcon.1, nx_zero])

open scoped Classical in
private theorem cnt_eq (_hg : Gd K g) {t : ℕ} (ht : t ≠ 0) (A : Finset D) (hA :
  ∀ v, g v ≠ 0 → v ∈ A) :
    cnt g t = (A.filter fun v => g v = t).card := by
  rw [cnt, ← Set.ncard_coe_finset]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq, Finset.coe_filter]
  exact ⟨fun h => ⟨hA v (h ▸ ht), h⟩, fun h => h.2⟩

private theorem us_le (hg : Gd K g) {t : ℕ} (ht : t ≠ 0) : us K (mv K g r) t ≤ cnt g t := by
  classical
  rw [us_mv hg, cnt_eq hg ht (hg.2.toFinset ∪ (Finset.range K).image r)
    fun v hv => Finset.mem_union_left _ (hg.2.mem_toFinset.mpr hv)]
  exact Finset.card_le_card (Finset.filter_subset_filter _ Finset.subset_union_right)

/-- The counts after a round. -/
private theorem cnt_gx (hg : Gd K g) {t' : ℕ} (ht' : t' ≠ 0) (hlt : t' < Nt K) :
    cnt (gx K g r) t' = up K (cnt g) (mv K g r) t' := by
  classical
  set A := hg.2.toFinset ∪ (Finset.range K).image r with hA
  have hgA : ∀ v, g v ≠ 0 → v ∈ A := fun v hv =>
    Finset.mem_union_left _ (hg.2.mem_toFinset.mpr hv)
  set I := (Finset.range K).image r with hI
  have hIA : I ⊆ A := Finset.subset_union_right
  have hun : ∀ v ∉ I, ft K g r v = g v := fun v hv => ft_untouched fun k hk he =>
    hv (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, he⟩)
  have h1 : cnt (gx K g r) t' = (A.filter fun v => gx K g r v = t').card :=
    cnt_eq (gd_gx hg) ht' A fun v hv => by
      by_contra hcon
      refine hv ?_
      have h2 : g v = 0 := by_contra fun h => hcon (hgA v h)
      rw [gx, hun v fun h => hcon (hIA h), h2, nx_zero]
  have h2 : (A.filter fun v => gx K g r v = t').card =
      (I.filter fun v => gx K g r v = t').card +
        ((A \ I).filter fun v => nx K (g v) = t').card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff]
      by_cases hv : v ∈ I
      · simp [hv, hIA hv]
      · simp [hv, gx, hun v hv]
    · rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_filter, Finset.mem_sdiff] at hv hv'
      exact hv'.1.2 hv.1
  have h3 : ((A \ I).filter fun v => nx K (g v) = t').card =
      ∑ t ∈ Finset.range (Nt K), if t ≠ 0 ∧ nx K t = t' then
        cnt g t - us K (mv K g r) t else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := g) (t := Finset.range (Nt K))
      fun v _ => by simpa using (hg.1 v).1]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs with h
    · rw [cnt_eq hg h.1 A hgA, us_mv hg, ← Finset.card_sdiff_of_subset
        (Finset.filter_subset_filter _ hIA)]
      congr 1
      ext v
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨⟨h4, h5⟩, _⟩, h6⟩
        exact ⟨⟨h4, h6⟩, fun h7 => h5 h7.1⟩
      · rintro ⟨⟨h4, h5⟩, h6⟩
        exact ⟨⟨⟨h4, fun h7 => h6 ⟨h7, h5⟩⟩, by rw [h5]; exact h.2⟩, h5⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v hv he
      simp only [Finset.mem_filter] at hv
      refine h ⟨fun h0 => ht' ?_, by rw [← he]; exact hv.2⟩
      rw [← hv.2, he, h0, nx_zero]
  rw [h1, h2, h3, ← rp_mv hg, up, ad, add_left_comm]
  congr 1
  have h4 : (if inert K t' then cnt g t' - us K (mv K g r) t' else 0) =
      ∑ t ∈ Finset.range (Nt K), if t = t' ∧ inert K t then
        cnt g t - us K (mv K g r) t else 0 := by
    rw [Finset.sum_eq_single_of_mem t' (Finset.mem_range.mpr hlt)]
    · simp
    · intro t _ ht
      simp [ht]
  rw [h4, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht := Finset.mem_range.mp ht
  by_cases hin : inert K t
  · rw [nx_inert ht hin]
    by_cases h5 : t = t'
    · subst h5
      simp [hin, ht']
    · simp [h5]
  · simp [hin]

private theorem dg_st {t i : ℕ} (hi : K ≤ i) : dg 2 (st K t) i = dg 2 t i := by
  have h1 : st K t = 0 + 2 ^ K * (t / 2 ^ K) := by rw [st]; ring
  have h2 := Nat.mod_add_div t (2 ^ K)
  rw [h1, dg_add_hi (by positivity) hi]
  conv_rhs => rw [← h2, dg_add_hi (Nat.mod_lt _ (by positivity)) hi]

/-- Every abstract move that uses available values is the move of some row. -/
private theorem realize [Infinite D] (hg : Gd K g) {s : ℕ} (hs : s < Nt K ^ K) (hw : wf K s)
    (hu : ∀ t, t ≠ 0 → us K s t ≤ cnt g t) : ∃ r : ℕ → D, mv K g r = s := by
  classical
  let Rp : ℕ → Finset ℕ := fun t =>
    (Finset.range K).filter fun k => rep K s k ∧ st K (tau K s k) = t
  have hcard : ∀ t, (Rp t).card = us K s t := fun t => by
    rw [us, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hf : ∀ t, ∃ f : ℕ → D, (∀ k ∈ Rp t, g (f k) = t) ∧ Set.InjOn f (Rp t) := by
    intro t
    obtain ⟨S, hS, hSc⟩ : ∃ S : Finset D, (∀ v ∈ S, g v = t) ∧ S.card = (Rp t).card := by
      by_cases ht : t = 0
      · subst ht
        have hinf : {v | g v = 0}.Infinite := by
          have := hg.2.infinite_compl
          refine this.mono fun v hv => ?_
          simpa using hv
        obtain ⟨S, h1, h2⟩ := hinf.exists_subset_card_eq (Rp 0).card
        exact ⟨S, fun v hv => h1 hv, h2⟩
      · have h1 := hu t ht
        rw [← hcard, cnt_eq hg ht hg.2.toFinset fun v hv => hg.2.mem_toFinset.mpr hv] at h1
        obtain ⟨S, h2, h3⟩ := Finset.exists_subset_card_eq h1
        exact ⟨S, fun v hv => (Finset.mem_filter.mp (h2 hv)).2, h3⟩
    let e := Finset.equivOfCardEq hSc.symm
    obtain ⟨v0⟩ : Nonempty D := inferInstance
    refine ⟨fun k => if h : k ∈ Rp t then (e ⟨k, h⟩).1 else v0, fun k hk => ?_, ?_⟩
    · simp only [hk, dite_eq_left]
      exact hS _ (e ⟨k, hk⟩).2
    · intro k hk k' hk' he
      simp only [Finset.mem_coe.mp hk, Finset.mem_coe.mp hk', dite_eq_left] at he
      have := e.injective (Subtype.ext he)
      simpa using this
  choose f hfg hfi using hf
  have hex : ∀ k, ∃ j, k < K → dg 2 (tau K s k) j = 1 := fun k => ⟨k, fun hk => (hw k hk).1⟩
  let ro : ℕ → ℕ := fun k => Nat.find (hex k)
  have hro1 : ∀ k < K, dg 2 (tau K s k) (ro k) = 1 := fun k hk => Nat.find_spec (hex k) hk
  have hro2 : ∀ k < K, ro k ≤ k := fun k hk => Nat.find_min' (hex k) fun _ => (hw k hk).1
  have hro3 : ∀ k < K, tau K s (ro k) = tau K s k := fun k hk =>
    (hw k hk).2 _ ((hro2 k hk).trans_lt hk) (hro1 k hk)
  have hro4 : ∀ k < K, ro k ∈ Rp (st K (tau K s k)) := fun k hk => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hro2 k hk).trans_lt hk), fun j hj => ?_,
      by rw [hro3 k hk]⟩
    rw [hro3 k hk]
    have h1 := Nat.find_min (hex k) hj
    have h2 := dg_two (tau K s k) j
    tauto
  have hro5 : ∀ j < K, ∀ k < K, tau K s j = tau K s k → ro j = ro k := fun j hj k hk h => by
    refine le_antisymm (Nat.find_min' (hex j) fun _ => ?_) (Nat.find_min' (hex k) fun _ => ?_)
    · rw [h]
      exact hro1 k hk
    · rw [← h]
      exact hro1 j hj
  let r : ℕ → D := fun k => f (st K (tau K s k)) (ro k)
  have hgr : ∀ k < K, g (r k) = st K (tau K s k) := fun k hk => hfg _ _ (hro4 k hk)
  have hrr : ∀ j < K, ∀ k < K, r j = r k ↔ dg 2 (tau K s k) j = 1 := by
    intro j hj k hk
    constructor
    · intro h
      have h1 : st K (tau K s j) = st K (tau K s k) := by rw [← hgr j hj, ← hgr k hk, h]
      have h2 : ro j = ro k := by
        simp only [r, h1] at h
        exact hfi _ (by rw [← h1]; exact hro4 j hj) (hro4 k hk) h
      rw [← hro3 k hk, ← h2, hro3 j hj]
      exact (hw j hj).1
    · intro h
      have h1 := (hw k hk).2 j hj h
      simp only [r, h1, hro5 j hj k hk h1]
  refine ⟨r, dg_ext Nt_pos K (mv_lt hg) hs fun k hk => ?_⟩
  change tau K (mv K g r) k = tau K s k
  rw [tau_mv hg hk]
  refine dg_ext (by omega) _ (ft_lt hg _) (tau_lt s k) fun i _ => dg_iff ?_
  by_cases hi : i < K
  · rw [dg_ft_lo hg _ hi, hrr i hi k hk]
  · rw [dg_ft_hi hg _ (not_lt.mp hi), hgr k hk, dg_st (not_lt.mp hi)]

/-- The types of the values before round `i` of a data word. -/
private noncomputable def gs (K : ℕ) (d : ℕ → ℕ → D) : ℕ → D → ℕ
  | 0 => fun _ => 0
  | i + 1 => gx K (gs K d i) (d i)

private theorem gd_zero : Gd K (fun _ : D => 0) := ⟨fun _ => ⟨Nt_pos, by simp⟩, by simp⟩

private theorem gd_gs (d : ℕ → ℕ → D) (i : ℕ) : Gd K (gs K d i) := by
  induction i with
  | zero => exact gd_zero
  | succ i ih => exact gd_gx ih

private theorem gs_past (d : ℕ → ℕ → D) (i : ℕ) (v : D) {k : ℕ} (hk : k < K) :
    dg 2 (gs K d i v) ((K + 1) * K + k) = 1 ↔ ∃ j < i, d j k = v := by
  have h5 : (K + 2) * K = (K + 1) * K + K := by ring
  have h6 := K_le (K := K)
  induction i with
  | zero => simp [gs, dg_zero]
  | succ i ih =>
    rw [gs, gx, dg_nx _ (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      dg_ft_hi (gd_gs d i) _ (by omega), Nat.add_sub_cancel_left]
    have e : ∀ (P Q : Prop) [Decidable (P ∨ Q)], (if P ∨ Q then 1 else 0 : ℕ) = 1 ↔ P ∨ Q := by
      intro P Q _
      split_ifs with h <;> simp [h]
    refine (e _ _).trans ((or_congr ih (dg_ft_lo (gd_gs d i) _ hk)).trans ?_)
    constructor
    · rintro (⟨j, hj, h⟩ | h)
      · exact ⟨j, by omega, h⟩
      · exact ⟨i, by omega, h⟩
    · rintro ⟨j, hj, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h2 | rfl
      · exact .inl ⟨j, h2, h⟩
      · exact .inr h

private theorem gs_lag (d : ℕ → ℕ → D) {k : ℕ} (hk : k < K) : ∀ (i : ℕ) (v : D) (l :
  ℕ), 1 ≤ l → l ≤ K →
    (dg 2 (gs K d i v) (l * K + k) = 1 ↔ l ≤ i ∧ d (i - l) k = v) := by
  intro i
  induction i with
  | zero =>
    intro v l h1 h2
    simp only [gs, dg_zero]
    omega
  | succ i ih =>
    intro v l h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have h3 : (m + 1) * K + k = m * K + k + K := by ring
    have h4 : (m + 1) * K + k < (K + 1) * K := by
      have : (m + 1) * K ≤ K * K := Nat.mul_le_mul_right _ h2
      have h5 : (K + 1) * K = K * K + K := by ring
      omega
    have h6 := K1_le (K := K)
    rw [gs, gx, dg_nx _ (by omega), ite_eq_right (by omega), ite_eq_left h4, h3, Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [zero_mul, zero_add, dg_ft_lo (gd_gs d i) _ hk]
      simp
    · rw [dg_ft_hi (gd_gs d i) _ (by nlinarith), ih v m hm (by omega)]
      simp

/-- Lagged equality is a digit of the move. -/
private theorem lag_iff (d : ℕ → ℕ → D) (i : ℕ) {x y l : ℕ} (hx : x < K) (hy : y < K) (hl : l ≤ K) :
    dg 2 (tau K (mv K (gs K d i) (d i)) x) (l * K + y) = 1 ↔ l ≤ i ∧ d (i - l) y = d i x := by
  rw [tau_mv (gd_gs d i) hx]
  rcases Nat.eq_zero_or_pos l with rfl | h
  · rw [zero_mul, zero_add, dg_ft_lo (gd_gs d i) _ hy]
    simp
  · rw [dg_ft_hi (gd_gs d i) _ (by nlinarith), gs_lag d hy i _ l h hl]

/-- Past equality is a digit of the move. -/
private theorem past_iff (d : ℕ → ℕ → D) (i : ℕ) {x y : ℕ} (hx : x < K) (hy : y < K) :
    dg 2 (tau K (mv K (gs K d i) (d i)) x) ((K + 1) * K + y) = 1 ↔ ∃ j < i, d j y = d i x := by
  have h6 := K_le (K := K)
  rw [tau_mv (gd_gs d i) hx, dg_ft_hi (gd_gs d i) _ (by omega), gs_past d i _ hy]

/-- Types with an occurrence in the window have at most one value. -/
private theorem cnt_le_one (d : ℕ → ℕ → D) (i : ℕ) {t : ℕ} (ht : ¬inert K t) :
  cnt (gs K d i) t ≤ 1 := by
  have h0 : t ≠ 0 := by
    rintro rfl
    exact ht (by simp [inert])
  have instLocalAuto7 : Finite {v | gs K d i v = t} := (gd_gs d i).2.subset fun v hv => by
    simp only [Set.mem_ofPred_eq] at hv ⊢
    rwa [hv]
  rw [cnt, Set.ncard_le_one_iff_subsingleton]
  intro v hv w hw
  simp only [Set.mem_ofPred_eq] at hv hw
  have h1 : ∃ j < (K + 1) * K, dg 2 t j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact ht (mod_eq_zero_iff.mpr hcon)
  obtain ⟨j, hj, h⟩ := h1
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => by simp [h] at hj
  have hjK : K ≤ j := by
    by_contra hcon
    refine h ?_
    rw [← hv]
    exact mod_eq_zero_iff.mp ((gd_gs d i).1 v).2 j (not_le.mp hcon)
  have h1 : dg 2 t j = 1 := (dg_two t j).resolve_left h
  have h2 : j = j / K * K + j % K := by rw [mul_comm]; exact (Nat.div_add_mod j K).symm
  have h3 : 1 ≤ j / K := (Nat.one_le_div_iff hK).mpr hjK
  have h4 : j / K ≤ K := Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [mul_comm]))
  rw [h2] at h1
  have h5 := (gs_lag d (Nat.mod_lt j hK) i v _ h3 h4).mp (hv ▸ h1)
  have h6 := (gs_lag d (Nat.mod_lt j hK) i w _ h3 h4).mp (hw ▸ h1)
  exact h5.2.symm.trans h6.2

end Data

section Temporal

open Filter

private theorem unt_step {p q : ℕ → Prop} (i : ℕ) : (∃ j ≥ i, q j ∧ ∀ k, i ≤ k → k < j → p k) ↔
    q i ∨ (p i ∧ ∃ j ≥ i + 1, q j ∧ ∀ k, i + 1 ≤ k → k < j → p k) := by
  constructor
  · rintro ⟨j, hj, hq, hp⟩
    rcases eq_or_lt_of_le hj with rfl | h
    · exact .inl hq
    · exact .inr ⟨hp i le_rfl h, j, h, hq, fun k hk hk' => hp k (by omega) hk'⟩
  · rintro (h | ⟨h, j, hj, hq, hp⟩)
    · exact ⟨i, le_rfl, h, fun k h1 h2 => by omega⟩
    · refine ⟨j, by omega, hq, fun k h1 h2 => ?_⟩
      rcases eq_or_lt_of_le h1 with rfl | h3
      · exact h
      · exact hp k h3 h2

private theorem unt_char {u p q : ℕ → Prop} (h : ∀ i, u i ↔ q i ∨ (p i ∧ u (i + 1)))
    (hf : ∃ᶠ i in atTop, u i → q i) (i : ℕ) :
    u i ↔ ∃ j ≥ i, q j ∧ ∀ k, i ≤ k → k < j → p k := by
  have h1 : ∀ d i, q (i + d) → (∀ k, i ≤ k → k < i + d → p k) → u i := by
    intro d
    induction d with
    | zero => exact fun i hq _ => (h i).mpr (.inl hq)
    | succ d ih =>
      intro i hq hp
      refine (h i).mpr (.inr ⟨hp i le_rfl (by omega), ih (i + 1) ?_ fun k h1 h2 =>
        hp k (by omega) (by omega)⟩)
      rwa [show i + 1 + d = i + (d + 1) by omega]
  have h2 : ∀ d i, u i → (u (i + d) → q (i + d)) → ∃ j ≥ i, q j ∧ ∀ k, i ≤ k → k < j → p k := by
    intro d
    induction d with
    | zero => exact fun i hu hq => ⟨i, le_rfl, hq hu, fun k h1 h2 => by omega⟩
    | succ d ih =>
      intro i hu hq
      rcases (h i).mp hu with h3 | ⟨h3, h4⟩
      · exact ⟨i, le_rfl, h3, fun k h1 h2 => by omega⟩
      · exact (unt_step i).mpr (.inr ⟨h3, ih (i + 1) h4 (by
          rwa [show i + 1 + d = i + (d + 1) by omega])⟩)
  constructor
  · intro hu
    obtain ⟨j, hj, hq⟩ := (frequently_atTop.mp hf) i
    refine h2 (j - i) i hu ?_
    rwa [show i + (j - i) = j by omega]
  · rintro ⟨j, hj, hq, hp⟩
    refine h1 (j - i) i ?_ fun k h1 h2 => hp k h1 (by omega)
    rwa [show i + (j - i) = j by omega]

private theorem unt_freq {p q : ℕ → Prop} : ∃ᶠ i in atTop,
    (∃ j ≥ i, q j ∧ ∀ k, i ≤ k → k < j → p k) → q i := by
  rw [frequently_atTop]
  intro a
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨j, hj, hq, _⟩, _⟩ := hcon a le_rfl
  exact (hcon j hj).2 hq

private theorem snc_step {p q : ℕ → Prop} (i : ℕ) :
  (∃ j ≤ i + 1, q j ∧ ∀ k, j < k → k ≤ i + 1 → p k) ↔
    q (i + 1) ∨ (p (i + 1) ∧ ∃ j ≤ i, q j ∧ ∀ k, j < k → k ≤ i → p k) := by
  constructor
  · rintro ⟨j, hj, hq, hp⟩
    rcases eq_or_lt_of_le hj with rfl | h
    · exact .inl hq
    · exact .inr ⟨hp _ h le_rfl, j, by omega, hq, fun k hk hk' => hp k hk (by omega)⟩
  · rintro (h | ⟨h, j, hj, hq, hp⟩)
    · exact ⟨i + 1, le_rfl, h, fun k h1 h2 => by omega⟩
    · refine ⟨j, by omega, hq, fun k h1 h2 => ?_⟩
      rcases eq_or_lt_of_le h2 with rfl | h3
      · exact h
      · exact hp k h1 (by omega)

private theorem snc_zero {p q : ℕ → Prop} : (∃ j ≤ 0, q j ∧ ∀ k, j < k → k ≤ 0 → p k) ↔ q 0 :=
  ⟨fun ⟨j, hj, hq, _⟩ => by rwa [Nat.le_zero.mp hj] at hq,
    fun h => ⟨0, le_rfl, h, fun k h1 h2 => by omega⟩⟩

end Temporal

section Tableau

/-- The number `m` belongs to the truth set `T`. -/
private def Bt (T m : ℕ) : Prop := dg 2 T m = 1

/-- The truth set `T` agrees with the letter `a` and the move `s`, and with the Boolean
connectives. -/
private def Sta (K n T a s : ℕ) : Prop := ∀ m < n + 1,
  (m.unpair.1 = 0 → (Bt T m ↔ dg 2 a m.unpair.2 = 1)) ∧
  (m.unpair.1 = 1 ∨ 10 ≤ m.unpair.1 → Bt T m) ∧
  (m.unpair.1 = 2 → (Bt T m ↔ dg 2 (tau K s m.unpair.2.unpair.1)
    (m.unpair.2.unpair.2.unpair.1 * K + m.unpair.2.unpair.2.unpair.2) = 1)) ∧
  (m.unpair.1 = 3 → (Bt T m ↔
    dg 2 (tau K s m.unpair.2.unpair.1) ((K + 1) * K + m.unpair.2.unpair.2) = 1)) ∧
  (m.unpair.1 = 4 → (Bt T m ↔ ¬Bt T m.unpair.2)) ∧
  (m.unpair.1 = 5 → (Bt T m ↔ Bt T m.unpair.2.unpair.1 ∧ Bt T m.unpair.2.unpair.2))

/-- The truth sets of consecutive positions agree with the temporal operators. -/
private def Trs (n T T' : ℕ) : Prop := ∀ m < n + 1,
  (m.unpair.1 = 6 → (Bt T m ↔ Bt T' m.unpair.2)) ∧
  (m.unpair.1 = 7 → (Bt T' m ↔ Bt T m.unpair.2)) ∧
  (m.unpair.1 = 8 → (Bt T m ↔ Bt T m.unpair.2.unpair.2 ∨ (Bt T m.unpair.2.unpair.1 ∧ Bt T' m))) ∧
  (m.unpair.1 = 9 → (Bt T' m ↔ Bt T' m.unpair.2.unpair.2 ∨ (Bt T' m.unpair.2.unpair.1 ∧ Bt T m)))

/-- Initial-position constraints on past operators (`previous` false, `since` reduces to its second
argument); local propositional consistency is enforced separately by `Sta`. -/
private def Ini (n T : ℕ) : Prop := ∀ m < n + 1, (m.unpair.1 = 7 → ¬Bt T m) ∧
  (m.unpair.1 = 9 → (Bt T m ↔ Bt T m.unpair.2.unpair.2))

/-- The eventuality `m` is not pending. -/
private def Ful (T m : ℕ) : Prop := m.unpair.1 = 8 → Bt T m → Bt T m.unpair.2.unpair.2

/-- The truth sets `T` describe the word with letters `a` and moves `s`. -/
private def Sol (K n : ℕ) (a s T : ℕ → ℕ) : Prop := Ini n (T 0) ∧
  (∀ i, Sta K n (T i) (a i) (s i) ∧ Trs n (T i) (T (i + 1))) ∧
  ∀ m < n + 1, ∃ᶠ i in Filter.atTop, Ful (T i) m

private theorem arg_lt {m : ℕ} (h : m.unpair.1 ≠ 0) : m.unpair.2 < m := by
  conv_rhs => rw [← Nat.pair_unpair m]
  exact (Nat.right_le_pair 0 _).trans_lt (Nat.pair_lt_pair_left _ (Nat.pos_of_ne_zero h))

private theorem sol_unique {K n : ℕ} {a s T T' : ℕ → ℕ} (h : Sol K n a s T) (h' : Sol K n a s T') :
    ∀ m < n + 1, ∀ i, Bt (T i) m ↔ Bt (T' i) m := by
  obtain ⟨h0, h1, h2⟩ := h
  obtain ⟨h0', h1', h2'⟩ := h'
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm i
  have hs := fun i => (h1 i).1 m hm
  have hs' := fun i => (h1' i).1 m hm
  have ht := fun i => (h1 i).2 m hm
  have ht' := fun i => (h1' i).2 m hm
  by_cases hz : m.unpair.1 = 0
  · rw [(hs i).1 hz, (hs' i).1 hz]
  have a0 := arg_lt hz
  have a1 := (Nat.unpair_left_le m.unpair.2).trans_lt a0
  have a2 := (Nat.unpair_right_le m.unpair.2).trans_lt a0
  have i0 := ih _ a0 (by omega)
  have i1 := ih _ a1 (by omega)
  have i2 := ih _ a2 (by omega)
  by_cases h3 : m.unpair.1 = 1 ∨ 10 ≤ m.unpair.1
  · exact ⟨fun _ => (hs' i).2.1 h3, fun _ => (hs i).2.1 h3⟩
  by_cases h4 : m.unpair.1 = 2
  · rw [(hs i).2.2.1 h4, (hs' i).2.2.1 h4]
  by_cases h5 : m.unpair.1 = 3
  · rw [(hs i).2.2.2.1 h5, (hs' i).2.2.2.1 h5]
  by_cases h6 : m.unpair.1 = 4
  · rw [(hs i).2.2.2.2.1 h6, (hs' i).2.2.2.2.1 h6, i0]
  by_cases h7 : m.unpair.1 = 5
  · rw [(hs i).2.2.2.2.2 h7, (hs' i).2.2.2.2.2 h7, i1, i2]
  by_cases h8 : m.unpair.1 = 6
  · rw [(ht i).1 h8, (ht' i).1 h8, i0]
  by_cases h9 : m.unpair.1 = 7
  · cases i with
    | zero => exact iff_of_false ((h0 m hm).1 h9) ((h0' m hm).1 h9)
    | succ i => rw [(ht i).2.1 h9, (ht' i).2.1 h9, i0]
  by_cases h10 : m.unpair.1 = 8
  · rw [unt_char (u := fun i => Bt (T i) m) (fun i => (ht i).2.2.1 h10)
        ((h2 m hm).mono fun i hi => hi h10) i,
      unt_char (u := fun i => Bt (T' i) m) (fun i => (ht' i).2.2.1 h10)
        ((h2' m hm).mono fun i hi => hi h10) i]
    simp only [i1, i2]
  · have h11 : m.unpair.1 = 9 := by omega
    induction i with
    | zero => rw [(h0 m hm).2 h11, (h0' m hm).2 h11, i2]
    | succ i hi =>
      have hi : Bt (T i) m ↔ Bt (T' i) m := hi
      rw [(ht i).2.2.2 h11, (ht' i).2.2.2 h11, i1, i2, hi]

variable {D : Type*}

/-- Truth of the formula with code `m` at the positions of a word with letters `a` and data `d`. -/
private def sm (a : ℕ → ℕ) (d : ℕ → ℕ → D) (m : ℕ) : ℕ → Prop :=
  if h0 : m.unpair.1 = 0 then fun i => dg 2 (a i) m.unpair.2 = 1 else
  have a0 := arg_lt h0
  have a1 := (Nat.unpair_left_le m.unpair.2).trans_lt a0
  have a2 := (Nat.unpair_right_le m.unpair.2).trans_lt a0
  if m.unpair.1 = 2 then fun i => m.unpair.2.unpair.2.unpair.1 ≤ i ∧
    d (i - m.unpair.2.unpair.2.unpair.1) m.unpair.2.unpair.2.unpair.2 = d i m.unpair.2.unpair.1 else
  if m.unpair.1 = 3 then fun i => ∃ j < i, d j m.unpair.2.unpair.2 = d i m.unpair.2.unpair.1 else
  if m.unpair.1 = 4 then fun i => ¬sm a d m.unpair.2 i else
  if m.unpair.1 = 5 then
    fun i => sm a d m.unpair.2.unpair.1 i ∧ sm a d m.unpair.2.unpair.2 i else
  if m.unpair.1 = 6 then fun i => sm a d m.unpair.2 (i + 1) else
  if m.unpair.1 = 7 then fun i => ∃ j, j + 1 = i ∧ sm a d m.unpair.2 j else
  if m.unpair.1 = 8 then fun i => ∃ j ≥ i, sm a d m.unpair.2.unpair.2 j ∧
    ∀ k, i ≤ k → k < j → sm a d m.unpair.2.unpair.1 k else
  if m.unpair.1 = 9 then fun i => ∃ j ≤ i, sm a d m.unpair.2.unpair.2 j ∧
    ∀ k, j < k → k ≤ i → sm a d m.unpair.2.unpair.1 k else
  fun _ => True
termination_by m

private theorem sm_unt {a : ℕ → ℕ} {d : ℕ → ℕ → D} {m : ℕ} (h : m.unpair.1 = 8) (i : ℕ) :
    sm a d m i ↔ ∃ j ≥ i, sm a d m.unpair.2.unpair.2 j ∧
      ∀ k, i ≤ k → k < j → sm a d m.unpair.2.unpair.1 k := by
  rw [sm]
  simp [h]

private theorem sm_snc {a : ℕ → ℕ} {d : ℕ → ℕ → D} {m : ℕ} (h : m.unpair.1 = 9) (i : ℕ) :
    sm a d m i ↔ ∃ j ≤ i, sm a d m.unpair.2.unpair.2 j ∧
      ∀ k, j < k → k ≤ i → sm a d m.unpair.2.unpair.1 k := by
  rw [sm]
  simp [h]

/-- The true formulas of a word solve the tableau. -/
private theorem sol_sm (n : ℕ) (a : ℕ → ℕ) (d : ℕ → ℕ → D) :
    Sol (n + 1) n a (fun i => mv (n + 1) (gs (n + 1) d i) (d i))
      fun i => bs (n + 1) fun m => sm a d m i := by
  have hB : ∀ m < n + 1, ∀ i, Bt (bs (n + 1) fun m => sm a d m i) m ↔ sm a d m i :=
    fun m hm i => dg_bs hm
  have harg : ∀ m < n + 1, m.unpair.2 < n + 1 ∧ m.unpair.2.unpair.1 < n + 1 ∧
      m.unpair.2.unpair.2 < n + 1 := fun m hm =>
    ⟨(Nat.unpair_right_le m).trans_lt hm,
      ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m)).trans_lt hm,
      ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m)).trans_lt hm⟩
  refine ⟨fun m hm => ⟨fun h => ?_, fun h => ?_⟩, fun i => ⟨fun m hm => ⟨fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, fun m hm => ⟨fun h => ?_, fun h => ?_,
    fun h => ?_, fun h => ?_⟩⟩, fun m hm => ?_⟩
  · rw [hB m hm, sm]
    simp [h]
  · rw [hB m hm, hB _ (harg m hm).2.2, sm_snc h]
    exact snc_zero
  · rw [hB m hm, sm]
    simp [h]
  · rw [hB m hm, sm]
    have h1 : m.unpair.1 ≠ 0 := by omega
    have h2 : m.unpair.1 ≠ 2 := by omega
    have h3 : m.unpair.1 ≠ 3 := by omega
    have h4 : m.unpair.1 ≠ 4 := by omega
    have h5 : m.unpair.1 ≠ 5 := by omega
    have h6 : m.unpair.1 ≠ 6 := by omega
    have h7 : m.unpair.1 ≠ 7 := by omega
    have h8 : m.unpair.1 ≠ 8 := by omega
    have h9 : m.unpair.1 ≠ 9 := by omega
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · have h1 := (harg m hm).2.2
    rw [hB m hm, sm, lag_iff d i (harg m hm).2.1 ((Nat.unpair_right_le _).trans_lt h1)
      ((Nat.unpair_left_le _).trans h1.le)]
    simp [h]
  · rw [hB m hm, sm, past_iff d i (harg m hm).2.1 (harg m hm).2.2]
    simp [h]
  · rw [hB m hm, hB _ (harg m hm).1, sm]
    simp [h]
  · rw [hB m hm, hB _ (harg m hm).2.1, hB _ (harg m hm).2.2, sm]
    simp [h]
  · rw [hB m hm, hB _ (harg m hm).1, sm]
    simp [h]
  · rw [hB m hm, hB _ (harg m hm).1, sm]
    simp [h]
  · rw [hB m hm, hB m hm, hB _ (harg m hm).2.1, hB _ (harg m hm).2.2, sm_unt h, sm_unt h]
    exact unt_step i
  · rw [hB m hm, hB m hm, hB _ (harg m hm).2.1, hB _ (harg m hm).2.2, sm_snc h, sm_snc h]
    exact snc_step i
  · by_cases h : m.unpair.1 = 8
    · refine (unt_freq (p := sm a d m.unpair.2.unpair.1) (q := sm a d m.unpair.2.unpair.2)).mono
        fun i hi _ hb => ?_
      rw [hB _ (harg m hm).2.2]
      refine hi ?_
      rwa [hB m hm, sm_unt h] at hb
    · exact (Filter.Eventually.of_forall fun i h' => absurd h' h).frequently

end Tableau

section Certificates

variable (K n C Om L H : ℕ)

/-- The demand on coordinate `c`: eventualities below `n + 1`, then unbounded types. -/
private def prc (u s c : ℕ) : ℕ := if c < n + 1 then 1 else
  if ap Om (Nat.pair u (c - (n + 1))) = 1 then us K s (c - (n + 1)) else 0

/-- The supply of coordinate `c`. -/
private def poc (u s c : ℕ) : ℕ := if c < n + 1 then 0 else
  ad K (fun t => ap C (Nat.pair u t)) s (c - (n + 1))

/-- Coordinate `c` is refilled or not tracked. -/
private def isf (u T c : ℕ) : Prop := (c < n + 1 → Ful T c) ∧
  (n + 1 ≤ c → ap Om (Nat.pair u (c - (n + 1))) ≠ 1)

/-- The weight of coordinate `c` on level `j` at the product state `(u, T)`. -/
private def lm (j u T c : ℕ) : ℕ := ap L (Nat.pair j (Nat.pair (Nat.pair u T) c))

/-- The height on level `j` at the product state `(u, T)`. -/
private def ht (j u T : ℕ) : ℕ := ap H (Nat.pair j (Nat.pair u T))

/-- Level `j` drops by at least `k`. -/
private def Tig (j u T s u' T' k : ℕ) : Prop :=
  (∀ c < n + 1 + Nt K, lm L j u T c = lm L j u' T' c) ∧
  (∀ c < n + 1 + Nt K, isf n Om u T c → lm L j u T c = 0) ∧
  ∑ c ∈ Finset.range (n + 1 + Nt K), lm L j u T c * poc K n C u s c + ht H j u' T' + k ≤
    ∑ c ∈ Finset.range (n + 1 + Nt K), lm L j u T c * prc K n Om u s c + ht H j u T

/-- The levels drop lexicographically. -/
private def Lx (J u T s u' T' : ℕ) : Prop := ∃ j < J, Tig K n C Om L H j u T s u' T' 1 ∧
  ∀ i < j, Tig K n C Om L H i u T s u' T' 0

/-- The product states over an edge are closed and ranked. -/
private def Ech (J Re u a s u' : ℕ) : Prop := ∀ T < 2 ^ (n + 1), ∀ T' < 2 ^ (n + 1),
  ap Re (Nat.pair u T) = 1 → Sta K n T a s → Trs n T T' →
    ap Re (Nat.pair u' T') = 1 ∧ Lx K n C Om L H J u T s u' T'

variable {K n C Om L H}

private theorem lexO_iff {V N : Type*} [Fintype N] (R : List ((V → N → ℕ) × (V → ℕ))) (x y : V)
    (p : N → ℕ) (q : N → ℕ∞) : LexO R x p q y ↔ ∃ j, ∃ h : j < R.length,
      TightO R[j] x p q y 1 ∧ ∀ i, ∀ hi : i < j, TightO (R[i]'(hi.trans h)) x p q y 0 := by
  induction R with
  | nil => simp [LexO]
  | cons r R ih =>
    rw [LexO, ih]
    constructor
    · rintro (h | ⟨h, j, hj, h1, h2⟩)
      · exact ⟨0, by simp, h, fun i hi => absurd hi (by omega)⟩
      · refine ⟨j + 1, by simpa using hj, h1, fun i hi => ?_⟩
        cases i with
        | zero => exact h
        | succ i => exact h2 i (by omega)
    · rintro ⟨j, hj, h1, h2⟩
      cases j with
      | zero => exact .inl h1
      | succ j =>
        exact .inr ⟨h2 0 (by omega), j, by simpa using hj, h1, fun i hi => h2 (i + 1) (by omega)⟩

open Filter

open scoped Classical in
/-- The supply of a coordinate in a certificate, with refills. -/
private noncomputable def qoc (K n C Om u T s c : ℕ) :
  ℕ∞ := if isf n Om u T c then ⊤ else poc K n C u s c

private theorem tight_of_tig {j u T s u' T' k : ℕ} (h : Tig K n C Om L H j u T s u' T' k) :
    TightO (V := ℕ × ℕ) (N :=
      Fin (n + 1 + Nt K)) (fun x c => lm L j x.1 x.2 c, fun x => ht H j x.1 x.2)
      (u, T) (fun c => prc K n Om u s c) (fun c => qoc K n C Om u T s c) (u', T') k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨funext fun c => h1 c c.2, fun c hc => ?_, ?_⟩
  · simp only [qoc, ite_eq_left_iff, ENat.natCast_ne_top, imp_false, not_not] at hc
    exact h2 c c.2 hc
  · have h4 : ∑ c : Fin (n + 1 + Nt K), lm L j u T c * (qoc K n C Om u T s c).toNat =
        ∑ c ∈ Finset.range (n + 1 + Nt K), lm L j u T c * poc K n C u s c := by
      rw [← Fin.sum_univ_eq_sum_range fun c => lm L j u T c * poc K n C u s c]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [qoc]
      split_ifs with h
      · simp [h2 c c.2 h]
      · simp
    simp only
    rw [h4, Fin.sum_univ_eq_sum_range fun c => lm L j u T c * prc K n Om u s c]
    exact h3

/-- Ranks along a run are impossible when all eventualities are fulfilled and the unbounded types
are paid for. -/
private theorem rank_contra {J : ℕ} {u T s : ℕ → ℕ}
    (h : ∀ i, Lx K n C Om L H J (u i) (T i) (s i) (u (i + 1)) (T (i + 1)))
    (hf : ∀ m < n + 1, ∃ᶠ i in atTop, Ful (T i) m)
    (hc : ∀ t < Nt K, (∃ᶠ i in atTop, ap Om (Nat.pair (u i) t) ≠ 1) ∨ ∃ c : ℕ → ℕ, ∀ᶠ i in atTop,
      c (i + 1) + us K (s i) t ≤ c i + ad K (fun t => ap C (Nat.pair (u i) t)) (s i) t) :
        False := by
  refine lex_sound (V := ℕ × ℕ) (N := Fin (n + 1 + Nt K))
    ((List.range J).map fun j => (fun x c => lm L j x.1 x.2 c, fun x => ht H j x.1 x.2))
    (fun i => (u i, T i)) (fun i c => prc K n Om (u i) (s i) c)
    (fun i c => qoc K n C Om (u i) (T i) (s i) c) (.of_forall fun i => ?_) fun c => ?_
  · obtain ⟨j, hj, h1, h2⟩ := h i
    refine (lexO_iff _ _ _ _ _).mpr ⟨j, by simpa using hj, ?_, fun k hk => ?_⟩
    · simpa using tight_of_tig h1
    · simpa using tight_of_tig (h2 k hk)
  · by_cases hcn : (c : ℕ) < n + 1
    · refine .inl ((hf c hcn).mono fun i hi => ?_)
      exact ite_eq_left ⟨fun _ => hi, fun h => absurd h (by omega)⟩
    · rcases hc (c - (n + 1)) (by have := c.2; omega) with h1 | ⟨f, h1⟩
      · exact .inl (h1.mono fun i hi => ite_eq_left ⟨fun h => absurd h hcn, fun _ => hi⟩)
      · refine .inr ⟨f, h1.mono fun i hi => ?_⟩
        by_cases h3 : ap Om (Nat.pair (u i) (c - (n + 1))) = 1
        · have e1 : qoc K n C Om (u i) (T i) (s i) c = poc K n C (u i) (s i) c :=
            ite_eq_right fun h => h.2 (by omega) h3
          rw [e1, prc, ite_eq_right hcn, ite_eq_left h3, poc, ite_eq_right hcn]
          exact_mod_cast hi
        · have e1 : qoc K n C Om (u i) (T i) (s i) c = ⊤ :=
            ite_eq_left ⟨fun h => absurd h hcn, fun _ => h3⟩
          simp [e1]

variable (n)

/-- A certificate for the system: a finite strategy graph with counts, and product ranks. -/
private def SysC : Prop := ∃ U C L H J Re Mv Su u0 : ℕ, u0 < U ∧
  (∀ t < Nt (n + 1), t ≠ 0 → ap C (Nat.pair u0 t) = 0) ∧
  (∀ T < 2 ^ (n + 1), Ini n T → ¬Bt T n → ap Re (Nat.pair u0 T) = 1) ∧
  ∀ u < U, ∀ a < 2 ^ (n + 1), ap Mv (Nat.pair u a) < Nt (n + 1) ^ (n + 1) ∧
    ap Su (Nat.pair u a) < U ∧ wf (n + 1) (ap Mv (Nat.pair u a)) ∧
    (∀ t < Nt (n + 1), t ≠ 0 → us (n + 1) (ap Mv (Nat.pair u a)) t ≤ ap C (Nat.pair u t)) ∧
    (∀ t < Nt (n + 1), t ≠ 0 → ap C (Nat.pair (ap Su (Nat.pair u a)) t) ≤
      up (n + 1) (fun t => ap C (Nat.pair u t)) (ap Mv (Nat.pair u a)) t) ∧
    Ech (n + 1) n C 0 L H J Re u a (ap Mv (Nat.pair u a)) (ap Su (Nat.pair u a))

/-- A certificate for the environment: a finite graph with letters and with counts, some of them
unbounded, and product ranks. -/
private def EnvC : Prop := ∃ U C Om L H J Re At Su u0 : ℕ, u0 < U ∧
  (∀ t < Nt (n + 1), t ≠ 0 → ap C (Nat.pair u0 t) = 0 ∧ ap Om (Nat.pair u0 t) ≠ 1) ∧
  (∀ T < 2 ^ (n + 1), Ini n T → Bt T n → ap Re (Nat.pair u0 T) = 1) ∧
  ∀ u < U, (∀ t < Nt (n + 1), ap Om (Nat.pair u t) = 1 → inert (n + 1) t ∧ t ≠ 0) ∧
    ∀ s < Nt (n + 1) ^ (n + 1), wf (n + 1) s →
    (∀ t < Nt (n + 1), t ≠ 0 → ap Om (Nat.pair u t) ≠ 1 →
      us (n + 1) s t ≤ ap C (Nat.pair u t)) →
    (∀ t < Nt (n + 1), ¬inert (n + 1) t → up (n + 1) (fun t => ap C (Nat.pair u t)) s t ≤ 1) →
    ap Su (Nat.pair u s) < U ∧
    (∀ t < Nt (n + 1), t ≠ 0 → ap Om (Nat.pair (ap Su (Nat.pair u s)) t) ≠ 1 →
      ap Om (Nat.pair u t) ≠ 1 ∧ ap C (Nat.pair (ap Su (Nat.pair u s)) t) =
        up (n + 1) (fun t => ap C (Nat.pair u t)) s t) ∧
    Ech (n + 1) n C Om L H J Re u (ap At u) s (ap Su (Nat.pair u s))

end Certificates

section Soundness

open Filter

variable {D : Type*} {n : ℕ}

private theorem us_le_K (K s t : ℕ) : us K s t ≤ K := by
  refine (Finset.sum_le_card_nsmul _ _ 1 fun k _ => by split_ifs <;> omega).trans (by simp)

private theorem ad_congr {K : ℕ} {c c' : ℕ → ℕ} (h : ∀ t < Nt K, t ≠ 0 → ¬inert K t → c t = c' t)
    (s t' : ℕ) : ad K c s t' = ad K c' s t' := by
  rw [ad, ad]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  split_ifs with h1
  · rw [h t (Finset.mem_range.mp ht) h1.1 h1.2.1]
  · rfl

private theorem up_mono {K : ℕ} {c c' : ℕ → ℕ} (h : ∀ t < Nt K, t ≠ 0 → c t ≤ c' t) (s : ℕ) {t' : ℕ}
    (ht' : t' < Nt K) (h0 : t' ≠ 0) : up K c s t' ≤ up K c' s t' := by
  rw [up, up, ad, ad]
  refine Nat.add_le_add ?_ (Nat.add_le_add le_rfl (Finset.sum_le_sum fun t ht => ?_))
  · split_ifs
    · exact Nat.sub_le_sub_right (h t' ht' h0) _
    · exact le_rfl
  · split_ifs with h1
    · exact Nat.sub_le_sub_right (h t (Finset.mem_range.mp ht) h1.1) _
    · exact le_rfl

private theorem cnt_zero {t : ℕ} (ht : t ≠ 0) : cnt (fun _ : D => 0) t = 0 := by
  have : {v : D | 0 = t} = ∅ := by
    ext v
    simpa using fun h => ht h.symm
  rw [cnt, this, Set.ncard_empty]

/-- The nodes visited in an environment certificate. -/
private noncomputable def en (K Su u0 : ℕ) (d : ℕ → ℕ → D) : ℕ → ℕ
  | 0 => u0
  | i + 1 => ap Su (Nat.pair (en K Su u0 d i) (mv K (gs K d i) (d i)))

private theorem gs_congr {K : ℕ} {d d' : ℕ → ℕ → D} {i : ℕ} (h : ∀ j < i, d j = d' j) :
    gs K d i = gs K d' i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [gs, gs, ih fun j hj => h j (by omega), h i (by omega)]

private theorem en_congr {K Su u0 : ℕ} {d d' : ℕ → ℕ → D} {i : ℕ} (h : ∀ j < i, d j = d' j) :
    en K Su u0 d i = en K Su u0 d' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [en, en, ih fun j hj => h j (by omega), h i (by omega), gs_congr fun j hj => h j (by omega)]

private theorem envC_sound (h : EnvC n) : ∃ E : (ℕ → ℕ → D) → ℕ → ℕ,
    (∀ d d' i, (∀ j < i, d j = d' j) → E d i = E d' i) ∧ ∀ d, ¬sm (E d) d n 0 := by
  obtain ⟨U, C, Om, L, H, J, Re, At, Su, u0, hu0, h0, hI, hstep⟩ := h
  refine ⟨fun d i => ap At (en (n + 1) Su u0 d i), fun d d' i h => congrArg (ap At) (en_congr h),
    fun d hd => ?_⟩
  set a : ℕ → ℕ := fun i => ap At (en (n + 1) Su u0 d i) with ha
  set u : ℕ → ℕ := en (n + 1) Su u0 d with hu
  set g := gs (n + 1) d with hg
  set s : ℕ → ℕ := fun i => mv (n + 1) (g i) (d i) with hs
  have hgd : ∀ i, Gd (n + 1) (g i) := gd_gs d
  obtain ⟨hs0, hs1, hs2⟩ := sol_sm n a d
  set T : ℕ → ℕ := fun i => bs (n + 1) fun m => sm a d m i with hT
  have key : ∀ i, u i < U ∧ (∀ t < Nt (n + 1), t ≠ 0 → ap Om (Nat.pair (u i) t) ≠ 1 →
      cnt (g i) t = ap C (Nat.pair (u i) t)) ∧ ap Re (Nat.pair (u i) (T i)) = 1 := by
    intro i
    induction i with
    | zero =>
      refine ⟨hu0, fun t ht ht0 _ => ?_, hI _ (bs_lt _ _) hs0 ?_⟩
      · exact (cnt_zero ht0).trans (h0 t ht ht0).1.symm
      · exact (dg_bs (Nat.lt_succ_self n)).mpr hd
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨h4, h5⟩ := hstep _ h1
      have hlegal : ∀ t < Nt (n + 1), t ≠ 0 → ap Om (Nat.pair (u i) t) ≠ 1 →
          us (n + 1) (s i) t ≤ ap C (Nat.pair (u i) t) := fun t ht ht0 ho => by
        rw [← h2 t ht ht0 ho]
        exact us_le (hgd i) ht0
      have hupc : ∀ t < Nt (n + 1), t ≠ 0 → ap Om (Nat.pair (u i) t) ≠ 1 →
          cnt (g (i + 1)) t = up (n + 1) (fun t => ap C (Nat.pair (u i) t)) (s i) t := by
        intro t ht ht0 ho
        refine (cnt_gx (hgd i) ht0 ht).trans ?_
        rw [up, up, h2 t ht ht0 ho, ad_congr fun t ht ht0 hin =>
          h2 t ht ht0 fun ho => hin (h4 t ht ho).1]
      obtain ⟨h6, h7, h8⟩ := h5 (s i) (mv_lt (hgd i)) (wf_mv (hgd i)) hlegal fun t ht hin => by
        have ht0 : t ≠ 0 := by
          rintro rfl
          exact hin (by simp [inert])
        rw [← hupc t ht ht0 fun ho => hin (h4 t ht ho).1]
        exact cnt_le_one d (i + 1) hin
      refine ⟨h6, fun t ht ht0 ho => ?_, (h8 _ (bs_lt _ _) _ (bs_lt _ _) h3 (hs1 i).1 (hs1 i).2).1⟩
      obtain ⟨h9, h10⟩ := h7 t ht ht0 ho
      rw [hupc t ht ht0 h9]
      exact h10.symm
  have hin : ∀ i, ∀ t < Nt (n + 1), ap Om (Nat.pair (u i) t) = 1 → inert (n + 1) t ∧ t ≠ 0 :=
    fun i => (hstep _ (key i).1).1
  refine rank_contra (K := n + 1) (n := n) (C := C) (Om := Om) (L := L) (H := H) (J := J)
    (u := u) (T := T) (s := s) (fun i => ?_) hs2 fun t ht => ?_
  · obtain ⟨h1, h2, h3⟩ := key i
    have h5 := (hstep _ h1).2 (s i) (mv_lt (hgd i)) (wf_mv (hgd i)) (fun t ht ht0 ho => by
      rw [← h2 t ht ht0 ho]
      exact us_le (hgd i) ht0) fun t ht hni => by
        have ht0 : t ≠ 0 := by
          rintro rfl
          exact hni (by simp [inert])
        have ho : ap Om (Nat.pair (u i) t) ≠ 1 := fun ho => hni (hin i t ht ho).1
        have := cnt_le_one d (i + 1) hni
        have h6 := cnt_gx (r := d i) (hgd i) ht0 ht
        rw [up, h2 t ht ht0 ho, ad_congr fun t ht ht0 hin' =>
          h2 t ht ht0 fun ho => hin' (hin i t ht ho).1] at h6
        rw [up]
        exact h6 ▸ this
    exact (h5.2.2 _ (bs_lt _ _) _ (bs_lt _ _) h3 (hs1 i).1 (hs1 i).2).2
  · by_cases hfr : ∃ᶠ i in atTop, ap Om (Nat.pair (u i) t) ≠ 1
    · exact .inl hfr
    · refine .inr ⟨fun i => cnt (g i) t, (not_frequently.mp hfr).mono fun i hi => ?_⟩
      rw [not_not] at hi
      obtain ⟨h1, h2⟩ := hin i t ht hi
      have h3 : cnt (g (i + 1)) t = up (n + 1) (cnt (g i)) (s i) t := cnt_gx (hgd i) h2 ht
      have h4 : us (n + 1) (s i) t ≤ cnt (g i) t := us_le (hgd i) h2
      rw [up, ite_eq_left h1, ad_congr fun t ht ht0 hin' =>
        (key i).2.1 t ht ht0 fun ho => hin' (hin i t ht ho).1] at h3
      change cnt (g (i + 1)) t + us (n + 1) (s i) t ≤ cnt (g i) t +
        ad (n + 1) (fun t => ap C (Nat.pair (u i) t)) (s i) t
      omega

open scoped Classical in
/-- A row with a given abstract move, when there is one. -/
private noncomputable def rw' [Nonempty D] (K : ℕ) (g : D → ℕ) (s : ℕ) : ℕ → D :=
  if h : ∃ r, mv K g r = s then h.choose else fun _ => Classical.arbitrary D

/-- The nodes and the types of values when the system follows a certificate. -/
private noncomputable def sn [Nonempty D] (K Mv Su u0 : ℕ) (a : ℕ → ℕ) : ℕ → ℕ × (D → ℕ)
  | 0 => (u0, fun _ => 0)
  | i + 1 => let x := sn K Mv Su u0 a i
    (ap Su (Nat.pair x.1 (a i)), gx K x.2 (rw' K x.2 (ap Mv (Nat.pair x.1 (a i)))))

private theorem sn_congr [Nonempty D] {K Mv Su u0 : ℕ} {a a' : ℕ → ℕ} {i : ℕ} (h :
  ∀ j < i, a j = a' j) :
    sn (D := D) K Mv Su u0 a i = sn K Mv Su u0 a' i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [sn, ih fun j hj => h j (by omega), h i (by omega)]

private theorem sysC_sound [Infinite D] (h : SysC n) : ∃ F : (ℕ → ℕ) → ℕ → ℕ → D,
    (∀ a a' i, (∀ j ≤ i, a j = a' j) → F a i = F a' i) ∧
    ∀ a, (∀ i, a i < 2 ^ (n + 1)) → sm a (F a) n 0 := by
  obtain ⟨U, C, L, H, J, Re, Mv, Su, u0, hu0, h0, hI, hstep⟩ := h
  let S := fun a i => sn (D := D) (n + 1) Mv Su u0 a i
  refine ⟨fun a i => rw' (n + 1) (S a i).2 (ap Mv (Nat.pair (S a i).1 (a i))), fun a a' i h => ?_,
    fun a hab => ?_⟩
  · have : S a i = S a' i := sn_congr fun j hj => h j hj.le
    simp only [this, h i le_rfl]
  · set d : ℕ → ℕ → D := fun i => rw' (n + 1) (S a i).2 (ap Mv (Nat.pair (S a i).1 (a i))) with hd
    by_contra hcon
    set u : ℕ → ℕ := fun i => (S a i).1 with hu
    have hg : ∀ i, (S a i).2 = gs (n + 1) d i := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [gs, ← ih]; rfl
    set g := gs (n + 1) d with hgdef
    have hgd : ∀ i, Gd (n + 1) (g i) := gd_gs d
    set s : ℕ → ℕ := fun i => mv (n + 1) (g i) (d i) with hs
    obtain ⟨hs0, hs1, hs2⟩ := sol_sm n a d
    set T : ℕ → ℕ := fun i => bs (n + 1) fun m => sm a d m i with hT
    have hmv : ∀ i, u i < U → (∀ t < Nt (n + 1), t ≠ 0 → ap C (Nat.pair (u i) t) ≤ cnt (g i) t) →
        s i = ap Mv (Nat.pair (u i) (a i)) := by
      intro i h1 h2
      obtain ⟨h3, _, h4, h5, _⟩ := hstep _ h1 _ (hab i)
      have hex : ∃ r : ℕ → D, mv (n + 1) (S a i).2 r = ap Mv (Nat.pair (u i) (a i)) := by
        rw [hg]
        refine realize (hgd i) h3 h4 fun t ht0 => ?_
        by_cases ht : t < Nt (n + 1)
        · exact (h5 t ht ht0).trans (h2 t ht ht0)
        · refine le_of_eq_of_le ?_ (Nat.zero_le _)
          rw [us, Finset.sum_eq_zero]
          intro k _
          rw [ite_eq_right]
          rintro ⟨_, rfl⟩
          exact ht ((Nat.div_mul_le_self _ _).trans_lt (tau_lt _ _))
      have h6 : d i = hex.choose := dite_eq_left hex
      change mv (n + 1) (g i) (d i) = _
      rw [h6, ← hg]
      exact hex.choose_spec
    have key : ∀ i, u i < U ∧ (∀ t < Nt (n + 1), t ≠ 0 → ap C (Nat.pair (u i) t) ≤ cnt (g i) t) ∧
        ap Re (Nat.pair (u i) (T i)) = 1 := by
      intro i
      induction i with
      | zero =>
        refine ⟨hu0, fun t ht ht0 => (h0 t ht ht0).le.trans (Nat.zero_le _),
          hI _ (bs_lt _ _) hs0 fun h => hcon ((dg_bs (Nat.lt_succ_self n)).mp h)⟩
      | succ i ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        have hsi := hmv i h1 h2
        obtain ⟨_, h6, _, _, h7, h8⟩ := hstep _ h1 _ (hab i)
        rw [← hsi] at h7 h8
        refine ⟨h6, fun t ht ht0 => (h7 t ht ht0).trans ?_,
          (h8 _ (bs_lt _ _) _ (bs_lt _ _) h3 (hs1 i).1 (hs1 i).2).1⟩
        exact (up_mono h2 _ ht ht0).trans (cnt_gx (hgd i) ht0 ht).ge
    refine rank_contra (K := n + 1) (n := n) (C := C) (Om := 0) (L := L) (H := H) (J := J)
      (u := u) (T := T) (s := s) (fun i => ?_) hs2 fun t ht => .inl ?_
    · obtain ⟨h1, h2, h3⟩ := key i
      have hsi := hmv i h1 h2
      obtain ⟨_, _, _, _, _, h8⟩ := hstep _ h1 _ (hab i)
      rw [← hsi] at h8
      exact (h8 _ (bs_lt _ _) _ (bs_lt _ _) h3 (hs1 i).1 (hs1 i).2).2
    · exact (Eventually.of_forall fun i => by simp [ap, dg]).frequently

end Soundness

section Completeness

open Filter

/-- Budgets that are finally sufficient force refills. -/
private theorem budget_freq {v : ℕ → ℕ} {P R : ℕ → Prop} [DecidablePred P] [DecidablePred R]
    (h : ∀ i, (v (i + 1) : ℕ∞) + ((if P i then 1 else 0 : ℕ) : ℕ∞) ≤
      v i + (if R i then (⊤ : ℕ∞) else 0)) (hP : ∃ᶠ i in atTop, P i) : ∃ᶠ i in atTop, R i := by
  by_contra hcon
  obtain ⟨N, hN⟩ := eventually_atTop.mp (not_frequently.mp hcon)
  have h1 : ∀ i ≥ N, v (i + 1) + (if P i then 1 else 0) ≤ v i := fun i hi => by
    have := h i
    rw [ite_eq_right (hN i hi), add_zero] at this
    exact_mod_cast this
  have h2 : ∀ d i, N ≤ i → v (i + d) ≤ v i := by
    intro d i hi
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      have := h1 (i + d) (by omega)
      rw [← Nat.add_assoc]
      omega
  have h3 : ∀ d, ∃ i ≥ N, v i + d ≤ v N := by
    intro d
    induction d with
    | zero => exact ⟨N, le_rfl, le_rfl⟩
    | succ d ih =>
      obtain ⟨i, hi, hd⟩ := ih
      obtain ⟨j, hj, hp⟩ := (frequently_atTop.mp hP) i
      have h4 := h2 (j - i) i hi
      rw [show i + (j - i) = j by omega] at h4
      have h5 := h1 j (by omega)
      rw [ite_eq_left hp] at h5
      exact ⟨j + 1, by omega, by omega⟩
  obtain ⟨i, _, hi⟩ := h3 (v N + 1)
  omega

open scoped Classical in
/-- Product ranks as numbers, or an accepted run of the product. -/
private theorem cert_ranks (n UU C Om : ℕ) {E : Type} [Finite E] (src tgt : E → Fin UU) (a s :
  E → ℕ)
    (I0 : Set ℕ) (u0 : Fin UU) :
    (∃ (e : ℕ → E) (T : ℕ → ℕ), src (e 0) = u0 ∧ T 0 ∈ I0 ∧
      (∀ i, tgt (e i) = src (e (i + 1)) ∧ Sta (n + 1) n (T i) (a (e i)) (s (e i)) ∧
        Trs n (T i) (T (i + 1))) ∧
      (∀ m < n + 1, ∃ᶠ i in atTop, Ful (T i) m) ∧
      ∃ c : ℕ → ℕ → ℕ, ∀ᶠ i in atTop, ∀ t < Nt (n + 1),
        ap Om (Nat.pair (src (e i)) t) = 1 → c (i + 1) t + us (n + 1) (s (e i)) t ≤
          c i t + ad (n + 1) (fun t => ap C (Nat.pair (src (e i)) t)) (s (e i)) t) ∨
    ∃ L H J Re, (∀ T ∈ I0, T < 2 ^ (n + 1) → ap Re (Nat.pair u0 T) = 1) ∧
      ∀ e, Ech (n + 1) n C Om L H J Re (src e) (a e) (s e) (tgt e) := by
  let Θ := Fin (2 ^ (n + 1))
  let NN := Fin (Nt (n + 1))
  let pre : E → NN → ℕ := fun e t =>
    if ap Om (Nat.pair (src e) t) = 1 then us (n + 1) (s e) t else 0
  let post : E → NN → ℕ∞ := fun e t => if ap Om (Nat.pair (src e) t) = 1 then
    (ad (n + 1) (fun t => ap C (Nat.pair (src e) t)) (s e) t : ℕ) else ⊤
  rcases ranks_or_run (M := Fin (n + 1)) src tgt (fun e => (a e, s e)) pre post
    (fun (T : Θ) (l : ℕ × ℕ) (T' : Θ) => Sta (n + 1) n T l.1 l.2 ∧ Trs n T T')
    (fun T m => Ful T m) {x | x.1 = u0 ∧ (x.2 : ℕ) ∈ I0} with
    ⟨x, ⟨hx1, hx2⟩, e, T, rfl, h1, h2, c, h3⟩ | ⟨Rch, R, hI, hR⟩
  · left
    refine ⟨e, fun i => T i, hx1, hx2, h1, fun m hm => h2 ⟨m, hm⟩,
      fun i t => if h : t < Nt (n + 1) then c i ⟨t, h⟩ else 0, h3.mono fun i hi t ht ho => ?_⟩
    have h4 := hi ⟨t, ht⟩
    simp only [pre, post, ite_eq_left ho] at h4
    simp only [dite_eq_left ht]
    exact_mod_cast h4
  · right
    let f : ℕ → ℕ := fun z =>
      if h : z.unpair.1 < R.length ∧ z.unpair.2.unpair.1.unpair.1 < UU ∧
        z.unpair.2.unpair.1.unpair.2 < 2 ^ (n + 1) then
        R[z.unpair.1].1 (⟨_, h.2.1⟩, ⟨_, h.2.2⟩)
          (if h1 : z.unpair.2.unpair.2 < n + 1 then .inl ⟨_, h1⟩ else
            if h2 : z.unpair.2.unpair.2 - (n + 1) < Nt (n + 1) then .inr ⟨_, h2⟩ else .inl 0)
      else 0
    let g : ℕ → ℕ := fun z =>
      if h : z.unpair.1 < R.length ∧ z.unpair.2.unpair.1 < UU ∧
        z.unpair.2.unpair.2 < 2 ^ (n + 1) then
        R[z.unpair.1].2 (⟨_, h.2.1⟩, ⟨_, h.2.2⟩) else 0
    let r : ℕ → ℕ := fun z => if ∃ x ∈ Rch, z = Nat.pair x.1 x.2 then 1 else 0
    have hbig : ∀ F : ℕ → ℕ, ∀ X, ∃ G, ∀ j < X, ∀ k < X,
      ap G (Nat.pair j k) = F (Nat.pair j k) := by
      intro F X
      obtain ⟨G, hG⟩ := exists_ap F ((X + 1) ^ 2)
      refine ⟨G, fun j hj k hk => hG _ ?_⟩
      refine (Nat.pair_lt_max_add_one_sq j k).trans_le (Nat.pow_le_pow_left ?_ 2)
      have := max_lt hj hk
      omega
    obtain ⟨Y, hY⟩ : ∃ Y, ∀ u < UU, ∀ T < 2 ^ (n + 1), ∀ c < n + 1 + Nt (n + 1),
        Nat.pair (Nat.pair u T) c < Y ∧ Nat.pair u T < Y := by
      refine ⟨((UU + 2 ^ (n + 1) + 1) ^ 2 + (n + 1 + Nt (n + 1)) + 1) ^ 2 + (UU + 2 ^ (n + 1)
        + 1) ^ 2,
        fun u hu T hT c hc => ?_⟩
      have h1 : Nat.pair u T < (UU + 2 ^ (n + 1) + 1) ^ 2 :=
        (Nat.pair_lt_max_add_one_sq u T).trans_le (Nat.pow_le_pow_left (by
          have : max u T ≤ UU + 2 ^ (n + 1) := max_le (by omega) (by omega)
          omega) 2)
      have h2 : Nat.pair (Nat.pair u T) c <
          ((UU + 2 ^ (n + 1) + 1) ^ 2 + (n + 1 + Nt (n + 1)) + 1) ^ 2 :=
        (Nat.pair_lt_max_add_one_sq _ c).trans_le (Nat.pow_le_pow_left (by
          have : max (Nat.pair u T) c ≤ (UU + 2 ^ (n + 1) + 1) ^ 2 + (n + 1 + Nt (n + 1)) :=
            max_le (by omega) (by omega)
          omega) 2)
      omega
    obtain ⟨L, hL⟩ := hbig f (R.length + Y)
    obtain ⟨H, hH⟩ := hbig g (R.length + Y)
    obtain ⟨Re, hRe⟩ := hbig r (UU + 2 ^ (n + 1))
    have hRe' : ∀ (u : Fin UU) (T : Θ), ap Re (Nat.pair u T) = 1 ↔ (u, T) ∈ Rch := by
      intro u T
      have hpos : 0 < 2 ^ (n + 1) := by positivity
      rw [hRe _ (by omega) _ (by have := T.2; omega)]
      have : (∃ x ∈ Rch, Nat.pair (u : ℕ) T = Nat.pair x.1 x.2) ↔ (u, T) ∈ Rch := by
        constructor
        · rintro ⟨⟨u', T'⟩, hx, h⟩
          obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp h
          rwa [Fin.ext h1, Fin.ext h2]
        · exact fun h => ⟨_, h, rfl⟩
      simp only [r, this]
      split_ifs with h <;> simp [h]
    have hLl : ∀ j (hj : j < R.length) (u : Fin UU) (T : Θ) (c : Fin (n + 1)),
        lm L j u T c = R[j].1 (u, T) (.inl c) := by
      intro j hj u T c
      have := hY u u.2 T T.2 c (by omega)
      rw [lm, hL _ (by omega) _ (by omega)]
      simp only [f, Nat.unpair_pair]
      rw [dite_eq_left ⟨hj, u.2, T.2⟩, dite_eq_left c.2]
    have hLr : ∀ j (hj : j < R.length) (u : Fin UU) (T : Θ) (t : NN),
        lm L j u T (n + 1 + t) = R[j].1 (u, T) (.inr t) := by
      intro j hj u T t
      have := hY u u.2 T T.2 (n + 1 + t) (by omega)
      rw [lm, hL _ (by omega) _ (by omega)]
      have e1 : n + 1 + (t : ℕ) - (n + 1) = t := by omega
      simp only [f, Nat.unpair_pair]
      rw [dite_eq_left ⟨hj, u.2, T.2⟩, dite_eq_right (by omega),
        dite_eq_left (by rw [e1]; exact t.2)]
      have e2 : ∀ h, (Sum.inr ⟨n + 1 + (t : ℕ) - (n + 1), h⟩ : Fin (n + 1) ⊕ NN) = .inr t :=
        fun h => congrArg Sum.inr (Fin.ext e1)
      rw [e2]
    have hHh : ∀ j (hj : j < R.length) (u : Fin UU) (T : Θ), ht H j u T = R[j].2 (u, T) := by
      intro j hj u T
      have := hY u u.2 T T.2 0 (by omega)
      rw [ht, hH _ (by omega) _ (by omega)]
      simp only [g, Nat.unpair_pair]
      rw [dite_eq_left ⟨hj, u.2, T.2⟩]
    have hcases : ∀ c < n + 1 + Nt (n + 1), (∃ m : Fin (n + 1), c = m) ∨
        ∃ t : NN, c = n + 1 + t := fun c hc => by
      by_cases h : c < n + 1
      · exact .inl ⟨⟨c, h⟩, rfl⟩
      · exact .inr ⟨⟨c - (n + 1), by omega⟩, by simp only; omega⟩
    have hsum : ∀ F : ℕ → ℕ, ∑ c ∈ Finset.range (n + 1 + Nt (n + 1)), F c =
        ∑ x : Fin (n + 1) ⊕ NN, F (Sum.elim (fun m : Fin (n + 1) => (m : ℕ)) (fun t :
          NN => n + 1 + (t : ℕ)) x) := by
      intro F
      rw [Finset.sum_range_add, Fintype.sum_sum_type, ← Fin.sum_univ_eq_sum_range,
        ← Fin.sum_univ_eq_sum_range fun c => F (n + 1 + c)]
      rfl
    have htig : ∀ j (hj : j < R.length) (e : E) (T T' : Θ) (k : ℕ),
        TightO R[j] (src e, T) (ppre (pre e)) (ppost (fun m : Fin (n + 1) => Ful T m) (post e))
          (tgt e, T') k → Tig (n + 1) n C Om L H j (src e) T (s e) (tgt e) T' k := by
      intro j hj e T T' k ⟨h1, h2, h3⟩
      refine ⟨fun c hc => ?_, fun c hc hf => ?_, ?_⟩
      · rcases hcases c hc with ⟨m, rfl⟩ | ⟨t, rfl⟩
        · rw [hLl j hj, hLl j hj, h1]
        · rw [hLr j hj, hLr j hj, h1]
      · rcases hcases c hc with ⟨m, rfl⟩ | ⟨t, rfl⟩
        · rw [hLl j hj]
          refine h2 _ ?_
          simp [ppost, hf.1 m.2]
        · rw [hLr j hj]
          refine h2 _ ?_
          have := hf.2 (by omega)
          rw [show n + 1 + (t : ℕ) - (n + 1) = t by omega] at this
          simp only [ppost, Sum.elim_inr, post, ite_eq_right this]
      · rw [hsum, hsum, hHh j hj, hHh j hj]
        refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
          (Finset.sum_le_sum fun x _ => ?_) _) _) (h3.trans (Nat.add_le_add_right
          (Finset.sum_le_sum fun x _ => ?_) _))
        · rcases x with m | t
          · have e1 : poc (n + 1) n C (src e) (s e) (m : ℕ) = 0 := ite_eq_left m.2
            change lm L j (src e) T (m : ℕ) * poc (n + 1) n C (src e) (s e) (m : ℕ) ≤ _
            rw [e1, mul_zero]
            exact Nat.zero_le _
          · have e1 : poc (n + 1) n C (src e) (s e) (n + 1 + (t : ℕ)) =
                ad (n + 1) (fun t => ap C (Nat.pair (src e) t)) (s e) t := by
              rw [poc, ite_eq_right (show ¬n + 1 + (t : ℕ) < n + 1 by omega),
                show n + 1 + (t : ℕ) - (n + 1) = t by omega]
            change lm L j (src e) T (n + 1 + (t : ℕ)) *
              poc (n + 1) n C (src e) (s e) (n + 1 + (t : ℕ)) ≤
                R[j].1 (src e, T) (.inr t) * (post e t).toNat
            by_cases ho : ap Om (Nat.pair (src e) t) = 1
            · have e2 : post e t =
                  (ad (n + 1) (fun t => ap C (Nat.pair (src e) t)) (s e) t : ℕ) := ite_eq_left ho
              rw [hLr j hj, e1, e2, ENat.toNat_natCast]
            · have e3 : R[j].1 (src e, T) (.inr t) = 0 := h2 (.inr t) (ite_eq_right ho)
              rw [hLr j hj, e3, zero_mul]
              exact Nat.zero_le _
        · rcases x with m | t
          · have e1 : prc (n + 1) n Om (src e) (s e) (m : ℕ) = 1 := ite_eq_left m.2
            change R[j].1 (src e, T) (.inl m) * 1 ≤
              lm L j (src e) T (m : ℕ) * prc (n + 1) n Om (src e) (s e) (m : ℕ)
            rw [e1, hLl j hj]
          · have e1 : prc (n + 1) n Om (src e) (s e) (n + 1 + (t : ℕ)) = pre e t := by
              rw [prc, ite_eq_right (show ¬n + 1 + (t : ℕ) < n + 1 by omega),
                show n + 1 + (t : ℕ) - (n + 1) = t by omega]
            change R[j].1 (src e, T) (.inr t) * pre e t ≤
              lm L j (src e) T (n + 1 + (t : ℕ)) *
                prc (n + 1) n Om (src e) (s e) (n + 1 + (t : ℕ))
            rw [e1, hLr j hj]
    refine ⟨L, H, R.length, Re, fun T hT hT' => (hRe' u0 ⟨T, hT'⟩).mpr (hI ⟨rfl, hT⟩),
      fun e T hT T' hT' hr hs ht => ?_⟩
    obtain ⟨h1, h2⟩ := hR e ⟨T, hT⟩ ⟨T', hT'⟩ ((hRe' (src e) ⟨T, hT⟩).mp hr) ⟨hs, ht⟩
    refine ⟨(hRe' (tgt e) ⟨T', hT'⟩).mpr h1, ?_⟩
    obtain ⟨j, hj, h3, h4⟩ := (lexO_iff _ _ _ _ _).mp h2
    exact ⟨j, hj, htig j hj e ⟨T, hT⟩ ⟨T', hT'⟩ 1 h3,
      fun i hi => htig i (hi.trans hj) e ⟨T, hT⟩ ⟨T', hT'⟩ 0 (h4 i hi)⟩

end Completeness

section CountGame

open Filter

variable {K J : ℕ} {S : Type}

/-- The counts at a position of the counter game. -/
private def cf (b : Fin (Nt K) → Bool) (v : Fin (Nt K) ⊕ Fin J → ℕ) (t : ℕ) : ℕ :=
  if h : t < Nt K then if inert K t then v (.inl ⟨t, h⟩) else if b ⟨t, h⟩ then 1 else 0 else 0

/-- The move `s` is possible as far as the finite part of the position is concerned. -/
private def lg (K : ℕ) (b : Fin (Nt K) → Bool) (s : ℕ) : Prop := s < Nt K ^ K ∧ wf K s ∧
  (∀ t < Nt K, t ≠ 0 → ¬inert K t → us K s t ≤ cf (J := 0) b (fun _ => 0) t) ∧
  ∀ t < Nt K, ¬inert K t → up K (cf (J := 0) b fun _ => 0) s t ≤ 1

open scoped Classical in
/-- The option of the counter game given by a move. -/
private noncomputable def opt (K J : ℕ) (δ : S → ℕ × ℕ → S) (e : S → ℕ) (bad : S → Prop)
    (q : (Fin (Nt K) → Bool) × S) (a s : ℕ) :
    Opt ((Fin (Nt K) → Bool) × S) (Fin (Nt K) ⊕ Fin J) :=
  ((fun t => decide (up K (cf (J := 0) q.1 fun _ => 0) s t = 1), δ q.2 (a, s)),
    Sum.elim (fun t => if inert K t ∧ (t : ℕ) ≠ 0 then us K s t else 0)
      (fun j => if e (δ q.2 (a, s)) = j ∧ bad (δ q.2 (a, s)) then 1 else 0),
    Sum.elim (fun t => if inert K t then (ad K (cf (J := 0) q.1 fun _ => 0) s t : ℕ) else 0)
      (fun j => if e (δ q.2 (a, s)) < j then ⊤ else 0))

private theorem cf_noninert (b : Fin (Nt K) → Bool) (v : Fin (Nt K) ⊕ Fin J → ℕ) {t : ℕ}
    (h : ¬inert K t) : cf b v t = cf (J := 0) b (fun _ => 0) t := by
  simp only [cf, ite_eq_right h]

private theorem cf_inert (b : Fin (Nt K) → Bool) (v : Fin (Nt K) ⊕ Fin J → ℕ) {t : ℕ} (ht :
  t < Nt K)
    (h : inert K t) : cf b v t = v (.inl ⟨t, ht⟩) := by
  simp only [cf, dite_eq_left ht, ite_eq_left h]

private theorem ad_cf (b : Fin (Nt K) → Bool) (v : Fin (Nt K) ⊕ Fin J → ℕ) (s t : ℕ) :
    ad K (cf b v) s t = ad K (cf (J := 0) b fun _ => 0) s t :=
  ad_congr (fun _ _ _ h => cf_noninert b v h) s t

private theorem up_noninert (b : Fin (Nt K) → Bool) (v : Fin (Nt K) ⊕ Fin J → ℕ) (s : ℕ) {t : ℕ}
    (h : ¬inert K t) : up K (cf b v) s t = up K (cf (J := 0) b fun _ => 0) s t := by
  rw [up, up, ite_eq_right h, ite_eq_right h, ad_cf]

/-- The finite part of the next position is exact. -/
private theorem cf_next {δ : S → ℕ × ℕ → S} {e : S → ℕ} {bad : S → Prop}
    {q : (Fin (Nt K) → Bool) × S} {a s : ℕ} (hl : lg K q.1 s) (v v' : Fin (Nt K) ⊕ Fin J → ℕ)
    {t : ℕ} (ht : t < Nt K) (h : ¬inert K t) :
    cf (opt K J δ e bad q a s).1.1 v' t = up K (cf q.1 v) s t := by
  have h1 := hl.2.2.2 t ht h
  rw [up_noninert _ _ _ h]
  simp only [cf, dite_eq_left ht, ite_eq_right h, opt, decide_eq_true_eq]
  split_ifs with h2
  · exact h2.symm
  · omega

/-- Streett acceptance on the deterministic run `drn s0 δ w` induced by input word `w`:
infinitely many bad visits at priority `j` imply infinitely many visits at priority `< j`
(linked to the tableau by `exists_aut`). -/
private def Str (δ : S → ℕ × ℕ → S) (s0 : S) (e : S → ℕ) (bad : S → Prop) (w : ℕ → ℕ × ℕ) : Prop :=
  ∀ j, (∃ᶠ k in atTop, e (drn s0 δ w (k + 1)) = j ∧ bad (drn s0 δ w (k + 1))) →
    ∃ᶠ k in atTop, e (drn s0 δ w (k + 1)) < j

/-- The automaton of a formula code. -/
private theorem exists_aut (n : ℕ) : ∃ (S : Type) (_ : Finite S) (s0 : S) (δ :
  S → ℕ × ℕ → S) (e : S → ℕ)
    (bad : S → Prop) (J : ℕ), (∀ s, e s < J) ∧ ∀ a s : ℕ → ℕ,
      (∃ T : ℕ → ℕ, (∀ i, T i < 2 ^ (n + 1)) ∧ Sol (n + 1) n a s T ∧ Bt (T 0) n) ↔
        Str δ s0 e bad fun i => (a i, s i) := by
  obtain ⟨S, hS, s0, δ, e, bad, J, h1, h2⟩ := exists_det (Λ := ℕ × ℕ) (Θ := Fin (2 ^ (n + 1)))
    (M := Fin (n + 1)) (fun T l T' => Sta (n + 1) n T l.1 l.2 ∧ Trs n T T')
    (fun T m => Ful T m) {T | Ini n T ∧ Bt T n}
  refine ⟨S, hS, s0, δ, e, bad, J, h1, fun a s => Iff.trans ?_ (h2 _)⟩
  constructor
  · rintro ⟨T, hT, ⟨h3, h4, h5⟩, h6⟩
    exact ⟨fun i => ⟨T i, hT i⟩, ⟨h3, h6⟩, h4, fun m => h5 m m.2⟩
  · rintro ⟨T, ⟨h3, h6⟩, h4, h5⟩
    exact ⟨fun i => T i, fun i => (T i).2, ⟨h3, h4, fun m hm => h5 ⟨m, hm⟩⟩, h6⟩

/-- The options of the counter game. -/
private noncomputable def Os (K J : ℕ) (δ : S → ℕ × ℕ → S) (e : S → ℕ) (bad : S → Prop)
    (q : (Fin (Nt K) → Bool) × S) (a : Fin (2 ^ K)) :
    Set (Opt ((Fin (Nt K) → Bool) × S) (Fin (Nt K) ⊕ Fin J)) :=
  {o | ∃ s, lg K q.1 s ∧ o = opt K J δ e bad q a s}

/-- A winning position of the counter game gives a certificate for the system. -/
private theorem sysC_of_win (n : ℕ) [Finite S] {s0 : S} {δ : S → ℕ × ℕ → S} {e : S → ℕ}
    {bad : S → Prop} {J : ℕ} (hJ : ∀ s, e s < J) (hacc : ∀ a s : ℕ → ℕ,
      (∃ T : ℕ → ℕ, (∀ i, T i < 2 ^ (n + 1)) ∧ Sol (n + 1) n a s T ∧ Bt (T 0) n) ↔
        Str δ s0 e bad fun i => (a i, s i))
    (β : Fin (Nt (n + 1)) ⊕ Fin J → ℕ) (hβ : ∀ t, β (.inl t) = 0)
    (hw : Win (Os (n + 1) J δ e bad) (fun _ => false, s0) β) : SysC n := by
  classical
  have instLocalAuto8 : Finite ((Fin (Nt (n + 1)) → Bool) × S) := inferInstance
  have := Fintype.ofFinite ((Fin (Nt (n + 1)) → Bool) × S)
  choose B hB hB' using fun q => exists_finite_basis
    {v : Fin (Nt (n + 1)) ⊕ Fin J → ℕ | Win (Os (n + 1) J δ e bad) q v}
  let Nd := {p : ((Fin (Nt (n + 1)) → Bool) × S) × (Fin (Nt (n + 1)) ⊕ Fin J → ℕ) // p.2 ∈ B p.1}
  have hNd : Finite Nd := by
    refine Set.Finite.to_subtype (s := {p : ((Fin (Nt (n + 1)) → Bool) × S) ×
      (Fin (Nt (n + 1)) ⊕ Fin J → ℕ) | p.2 ∈ B p.1}) ?_
    refine ((Set.finite_univ (α := (Fin (Nt (n + 1)) → Bool) × S)).prod
      (Finset.univ.biUnion B).finite_toSet).subset fun p hp => ⟨trivial, ?_⟩
    exact Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, hp⟩)
  obtain ⟨UU, ⟨ε⟩⟩ := Finite.exists_equiv_fin Nd
  obtain ⟨v0, hv0, hv0'⟩ := hB' _ β hw
  have hstep : ∀ (u : Fin UU) (a : Fin (2 ^ (n + 1))), ∃ (s : ℕ) (u' : Fin UU),
      lg (n + 1) (ε.symm u).1.1.1 s ∧
      (ε.symm u').1.1 = (opt (n + 1) J δ e bad (ε.symm u).1.1 a s).1 ∧
      (∀ x, (opt (n + 1) J δ e bad (ε.symm u).1.1 a s).2.1 x ≤ (ε.symm u).1.2 x) ∧
      ∀ x, ((ε.symm u').1.2 x : ℕ∞) + (opt (n + 1) J δ e bad (ε.symm u).1.1 a s).2.1 x ≤
        (ε.symm u).1.2 x + (opt (n + 1) J δ e bad (ε.symm u).1.1 a s).2.2 x := by
    intro u a
    obtain ⟨_, ⟨s, hs, rfl⟩, hp, v', hv', hle⟩ := win_step (hB _ _ (ε.symm u).2) a
    obtain ⟨v'', h1, h2⟩ := hB' _ v' hv'
    refine ⟨s, ε ⟨(_, v''), h1⟩, hs, by rw [Equiv.symm_apply_apply], hp, fun x => ?_⟩
    rw [Equiv.symm_apply_apply]
    have h3 := (Nat.cast_le (α := ℕ∞).mpr (h2 x)).trans (hle x)
    refine (add_le_add_left h3 _).trans ?_
    rw [add_right_comm]
    refine add_le_add_left ?_ _
    exact_mod_cast (Nat.sub_add_cancel (hp x)).le
  choose mvf suf h1 h2 h3 h4 using hstep
  have hbig : ∀ F : ℕ → ℕ, ∀ X, ∃ G, ∀ j < X, ∀ k < X, ap G (Nat.pair j k) = F (Nat.pair j k) := by
    intro F X
    obtain ⟨G, hG⟩ := exists_ap F ((X + 1) ^ 2)
    refine ⟨G, fun j hj k hk => hG _ ?_⟩
    refine (Nat.pair_lt_max_add_one_sq j k).trans_le (Nat.pow_le_pow_left ?_ 2)
    have := max_lt hj hk
    omega
  let C0 : Fin UU → ℕ → ℕ := fun u => cf (ε.symm u).1.1.1 (ε.symm u).1.2
  obtain ⟨C, hC⟩ := hbig (fun z => if h : z.unpair.1 < UU then C0 ⟨_, h⟩ z.unpair.2 else 0)
    (UU + Nt (n + 1))
  obtain ⟨Mv, hMv⟩ := hbig (fun z => if h : z.unpair.1 < UU ∧ z.unpair.2 < 2 ^ (n + 1) then
    mvf ⟨_, h.1⟩ ⟨_, h.2⟩ else 0) (UU + 2 ^ (n + 1))
  obtain ⟨Su, hSu⟩ := hbig (fun z => if h : z.unpair.1 < UU ∧ z.unpair.2 < 2 ^ (n + 1) then
    suf ⟨_, h.1⟩ ⟨_, h.2⟩ else 0) (UU + 2 ^ (n + 1))
  have hC' : ∀ (u : Fin UU), ∀ t < Nt (n + 1), ap C (Nat.pair u t) = C0 u t := fun u t ht => by
    rw [hC _ (by omega) _ (by omega)]
    simp only [Nat.unpair_pair]
    rw [dite_eq_left u.2]
  have hMv' : ∀ (u : Fin UU) (a :
    Fin (2 ^ (n + 1))), ap Mv (Nat.pair u a) = mvf u a := fun u a => by
    rw [hMv _ (Nat.lt_add_right _ u.2) _ (by have := a.2; omega)]
    simp only [Nat.unpair_pair]
    rw [dite_eq_left ⟨u.2, a.2⟩]
  have hSu' : ∀ (u : Fin UU) (a :
    Fin (2 ^ (n + 1))), ap Su (Nat.pair u a) = suf u a := fun u a => by
    rw [hSu _ (Nat.lt_add_right _ u.2) _ (by have := a.2; omega)]
    simp only [Nat.unpair_pair]
    rw [dite_eq_left ⟨u.2, a.2⟩]
  set u0 : Fin UU := ε ⟨((fun _ => false, s0), v0), hv0⟩ with hu0
  have hu0' : (ε.symm u0).1 = ((fun _ => false, s0), v0) := by rw [hu0, Equiv.symm_apply_apply]
  rcases cert_ranks n UU C 0 (E := Fin UU × Fin (2 ^ (n + 1))) Prod.fst (fun x => suf x.1 x.2)
    (fun x => x.2) (fun x => mvf x.1 x.2) {T | Ini n T ∧ ¬Bt T n ∧ T < 2 ^ (n + 1)} u0 with
    ⟨x, T, hx0, hT0, hx, hT, _⟩ | ⟨L, H, J', Re, hI, hR⟩
  · exfalso
    set w : ℕ → ℕ × ℕ := fun i => (x i).2 |>.1 |> fun a => (a, mvf (x i).1 (x i).2) with hwd
    have hrun : ∀ i, (ε.symm (x i).1).1.1.2 = drn s0 δ w i := by
      intro i
      induction i with
      | zero => rw [hx0, hu0']; rfl
      | succ i ih => rw [← (hx i).1, h2, drn, ← ih]; rfl
    have hstr : Str δ s0 e bad w := by
      intro j hj
      have hjJ : j < J := by
        obtain ⟨k, hk⟩ := hj.exists
        exact hk.1 ▸ hJ _
      refine budget_freq (v := fun i => (ε.symm (x i).1).1.2 (.inr ⟨j, hjJ⟩)) (fun i => ?_) hj
      have h5 := h4 (x i).1 (x i).2 (.inr ⟨j, hjJ⟩)
      rw [(hx i).1] at h5
      simp only [opt, Sum.elim_inr] at h5
      rw [hrun i] at h5
      exact h5
    obtain ⟨T', _, hs, hb⟩ := (hacc _ _).mpr hstr
    have hsol : Sol (n + 1) n (fun i => ((x i).2 : ℕ)) (fun i => mvf (x i).1 (x i).2) T :=
      ⟨hT0.1, fun i => (hx i).2, hT⟩
    exact hT0.2.1 ((sol_unique hsol hs n (Nat.lt_succ_self n) 0).mpr hb)
  · refine ⟨UU, C, L, H, J', Re, Mv, Su, u0, u0.2, fun t ht ht0 => ?_,
      fun T hT h5 h6 => hI T ⟨h5, h6, hT⟩ hT, fun u hu a ha => ?_⟩
    · rw [hC' u0 t ht]
      simp only [C0, hu0', cf, dite_eq_left ht]
      split_ifs with h5
      · exact Nat.le_zero.mp (le_of_le_of_eq (hv0' (.inl ⟨t, ht⟩)) (hβ _))
      · simp_all
      · rfl
    · have e1 := hMv' ⟨u, hu⟩ ⟨a, ha⟩
      have e2 := hSu' ⟨u, hu⟩ ⟨a, ha⟩
      simp only at e1 e2
      rw [e1, e2]
      have g1 := h1 ⟨u, hu⟩ ⟨a, ha⟩
      have g2 := h2 ⟨u, hu⟩ ⟨a, ha⟩
      have g3 := h3 ⟨u, hu⟩ ⟨a, ha⟩
      have g4 := h4 ⟨u, hu⟩ ⟨a, ha⟩
      have hC2 : ∀ t < Nt (n + 1), ap C (Nat.pair u t) = C0 ⟨u, hu⟩ t := hC' ⟨u, hu⟩
      refine ⟨g1.1, (suf _ _).2, g1.2.1, fun t ht ht0 => ?_, fun t ht ht0 => ?_,
        hR (⟨u, hu⟩, ⟨a, ha⟩)⟩
      · rw [hC2 t ht]
        by_cases hin : inert (n + 1) t
        · have h5 := g3 (.inl ⟨t, ht⟩)
          simp only [opt, Sum.elim_inl] at h5
          rw [ite_eq_left ⟨hin, ht0⟩] at h5
          exact h5.trans (cf_inert _ _ ht hin).ge
        · exact (g1.2.2.1 t ht ht0 hin).trans (cf_noninert _ _ hin).ge
      · have hup : up (n + 1) (fun t => ap C (Nat.pair u t)) (mvf ⟨u, hu⟩ ⟨a, ha⟩) t =
            up (n + 1) (C0 ⟨u, hu⟩) (mvf ⟨u, hu⟩ ⟨a, ha⟩) t :=
          le_antisymm (up_mono (fun t ht _ => (hC2 t ht).le) _ ht ht0)
            (up_mono (fun t ht _ => (hC2 t ht).ge) _ ht ht0)
        rw [hC' _ t ht, hup]
        by_cases hin : inert (n + 1) t
        · have h5 := g4 (.inl ⟨t, ht⟩)
          have h6 := g3 (.inl ⟨t, ht⟩)
          simp only [opt, Sum.elim_inl] at h5 h6
          rw [ite_eq_left ⟨hin, ht0⟩] at h5 h6
          rw [ite_eq_left hin] at h5
          norm_cast at h5
          rw [up, ite_eq_left hin]
          simp only [C0]
          rw [ad_cf, cf_inert _ _ ht hin, cf_inert _ _ ht hin]
          omega
        · simp only [C0]
          rw [g2]
          exact (cf_next (e := e) (bad := bad) g1 _ _ ht hin).le

end CountGame

section EnvCompleteness

open Filter

variable {S : Type}

/-- A counter game that the system cannot win gives a certificate for the environment. -/
private theorem envC_of_not_win (n : ℕ) [Finite S] {s0 : S} {δ : S → ℕ × ℕ → S} {e : S → ℕ}
    {bad : S → Prop} {J : ℕ} (_hJ : ∀ s, e s < J) (hacc : ∀ a s : ℕ → ℕ,
      (∃ T : ℕ → ℕ, (∀ i, T i < 2 ^ (n + 1)) ∧ Sol (n + 1) n a s T ∧ Bt (T 0) n) ↔
        Str δ s0 e bad fun i => (a i, s i))
    (hw : ∀ β : Fin (Nt (n + 1)) ⊕ Fin J → ℕ, (∀ t, β (.inl t) = 0) →
      ¬Win (Os (n + 1) J δ e bad) (fun _ => false, s0) β) : EnvC n := by
  classical
  let QQ := (Fin (Nt (n + 1)) → Bool) × S
  let NN := Fin (Nt (n + 1)) ⊕ Fin J
  have instLocalAuto9 : Nonempty (Fin (2 ^ (n + 1))) := ⟨⟨0, by positivity⟩⟩
  obtain ⟨B, hWB, Vs, τ, R, hV0, hVB, hV⟩ := env_ranks (Q := QQ) (A := Fin (2 ^ (n + 1))) (N := NN)
    (Os (n + 1) J δ e bad)
    (fun q a => ((Set.finite_Iio (Nt (n + 1) ^ (n + 1))).image fun s =>
      opt (n + 1) J δ e bad q a s).subset (by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨s, hs.1, rfl⟩)) (n + 2) (by
      rintro q a _ ⟨s, _, rfl⟩ (t | j)
      · simp only [opt, Sum.elim_inl]
        have := us_le_K (n + 1) s t
        split_ifs <;> omega
      · simp only [opt, Sum.elim_inr]
        split_ifs <;> omega) (fun _ => false, s0) (Set.range Sum.inr) (fun β hβ =>
      hw β fun t => hβ _ (by simp))
  let Vt : Set (QQ × (NN → ℕ)) := {p | p ∈ Vs ∧ ∀ j, p.2 (.inr j) = B}
  have hfin : Finite Vt := by
    have instLocalAuto10 : Finite QQ := inferInstance
    refine Set.Finite.to_subtype (((Set.finite_univ (α := QQ)).prod
      (Set.Finite.pi (ι := NN) fun _ => Set.finite_Iic B)).subset fun p hp => ⟨trivial, ?_⟩)
    exact fun x _ => hVB p hp.1 x
  obtain ⟨UU, ⟨ε⟩⟩ := Finite.exists_equiv_fin Vt
  let P : Fin UU → QQ × (NN → ℕ) := fun u => (ε.symm u).1
  have hP : ∀ u, P u ∈ Vs ∧ ∀ j, (P u).2 (.inr j) = B := fun u => (ε.symm u).2
  let om : Fin UU → ℕ → Prop := fun u t => ∃ h : t < Nt (n + 1), inert (n + 1) t ∧ t ≠ 0 ∧
    (P u).2 (.inl ⟨t, h⟩) = B
  let C0 : Fin UU → ℕ → ℕ := fun u => cf (P u).1.1 (P u).2
  let op : Fin UU → ℕ → Opt QQ NN := fun u s => opt (n + 1) J δ e bad (P u).1 (τ (P u)) s
  let ok : Fin UU → ℕ → Prop := fun u s => lg (n + 1) (P u).1.1 s ∧
    ∀ x, (op u s).2.1 x ≤ (P u).2 x
  have hsuc : ∀ u s, ∃ u' : Fin UU, ok u s →
      P u' = ((op u s).1, fun x => nv B ((P u).2 x) ((op u s).2.1 x) ((op u s).2.2 x)) ∧
      LexO R (P u) (fun x => if (P u).2 x = B then (op u s).2.1 x else 0)
        (fun x => if (P u).2 x = B then (op u s).2.2 x else ⊤) (P u') := by
    intro u s
    by_cases h : ok u s
    · obtain ⟨h1, h2⟩ := hV _ (hP u).1 (op u s) ⟨s, h.1, rfl⟩ h.2
      refine ⟨ε ⟨_, h1, fun j => ?_⟩, fun _ => ?_⟩
      · simp only [nv, (hP u).2 j, ite_true]
      · have h3 : P (ε ⟨_, h1, fun j => by simp only [nv, (hP u).2 j, ite_true]⟩) = _ :=
          congrArg Subtype.val (ε.symm_apply_apply _)
        exact ⟨h3, by rw [h3]; exact h2⟩
    · exact ⟨u, fun h' => absurd h' h⟩
  choose suc hsuc using hsuc
  have hbig : ∀ F : ℕ → ℕ, ∀ X, ∃ G, ∀ j < X, ∀ k < X, ap G (Nat.pair j k) = F (Nat.pair j k) := by
    intro F X
    obtain ⟨G, hG⟩ := exists_ap F ((X + 1) ^ 2)
    refine ⟨G, fun j hj k hk => hG _ ?_⟩
    refine (Nat.pair_lt_max_add_one_sq j k).trans_le (Nat.pow_le_pow_left ?_ 2)
    have := max_lt hj hk
    omega
  obtain ⟨C, hC⟩ := hbig (fun z => if h : z.unpair.1 < UU then C0 ⟨_, h⟩ z.unpair.2 else 0)
    (UU + Nt (n + 1))
  obtain ⟨Om, hOm⟩ := hbig (fun z => if h : z.unpair.1 < UU then
    if om ⟨_, h⟩ z.unpair.2 then 1 else 0 else 0) (UU + Nt (n + 1))
  obtain ⟨Su, hSu⟩ := hbig (fun z => if h : z.unpair.1 < UU then
    suc ⟨_, h⟩ z.unpair.2 else 0) (UU + Nt (n + 1) ^ (n + 1))
  obtain ⟨At, hAt⟩ := exists_ap (fun u => if h : u < UU then (τ (P ⟨u, h⟩) : ℕ) else 0) UU
  have hC' : ∀ (u : Fin UU), ∀ t < Nt (n + 1), ap C (Nat.pair u t) = C0 u t := fun u t ht => by
    rw [hC _ (by omega) _ (by omega)]
    simp only [Nat.unpair_pair]
    rw [dite_eq_left u.2]
  have hOm' : ∀ (u : Fin UU), ∀ t < Nt (n + 1), ap Om (Nat.pair u t) = 1 ↔ om u t :=
    fun u t ht => by
    rw [hOm _ (by omega) _ (by omega)]
    simp only [Nat.unpair_pair]
    rw [dite_eq_left u.2]
    split_ifs with h <;> simp [h]
  have hSu' : ∀ (u : Fin UU), ∀ s < Nt (n + 1) ^ (n + 1), ap Su (Nat.pair u s) = suc u s :=
    fun u s hs => by
      rw [hSu _ (by omega) _ (by omega)]
      simp only [Nat.unpair_pair]
      rw [dite_eq_left u.2]
  have hAt' : ∀ (u : Fin UU), ap At u = τ (P u) := fun u => by
    rw [hAt _ u.2, dite_eq_left u.2]
  have hupC : ∀ (u : Fin UU) (s : ℕ), ∀ t < Nt (n + 1), t ≠ 0 →
      up (n + 1) (fun t => ap C (Nat.pair u t)) s t = up (n + 1) (C0 u) s t := fun u s t ht ht0 =>
    le_antisymm (up_mono (fun t ht _ => (hC' u t ht).le) _ ht ht0)
      (up_mono (fun t ht _ => (hC' u t ht).ge) _ ht ht0)
  have hadC : ∀ (u : Fin UU) (s t : ℕ), ad (n + 1) (fun t => ap C (Nat.pair u t)) s t =
      ad (n + 1) (cf (J := 0) (P u).1.1 fun _ => 0) s t := fun u s t => by
    rw [ad_congr (c' := C0 u) (fun t ht _ _ => hC' u t ht), ad_cf]
  set q0 : QQ × (NN → ℕ) := ((fun _ => false, s0), fun x => if x ∈ Set.range Sum.inr then B else 0)
    with hq0
  set u0 : Fin UU := ε ⟨q0, hV0, fun j => by simp [hq0]⟩ with hu0
  have hu0' : P u0 = q0 := congrArg Subtype.val (ε.symm_apply_apply _)
  let E := {x : Fin UU × Fin (Nt (n + 1) ^ (n + 1)) // ok x.1 x.2}
  have instLocalAuto11 : Finite E := inferInstance
  rcases cert_ranks n UU C Om (E := E) (fun x => x.1.1) (fun x => suc x.1.1 x.1.2)
    (fun x => τ (P x.1.1)) (fun x => x.1.2) {T | Ini n T ∧ Bt T n ∧ T < 2 ^ (n + 1)} u0 with
    ⟨x, T, hx0, hT0, hx, hT, c, hc⟩ | ⟨L, H, J', Re, hI, hR⟩
  · exfalso
    let p : ℕ → QQ × (NN → ℕ) := fun i => P (x i).1.1
    let o : ℕ → Opt QQ NN := fun i => op (x i).1.1 (x i).1.2
    have hnext : ∀ i, p (i + 1) = ((o i).1, fun y => nv B ((p i).2 y) ((o i).2.1 y) ((o i).2.2 y)) ∧
        LexO R (p i) (fun y => if (p i).2 y = B then (o i).2.1 y else 0)
          (fun y => if (p i).2 y = B then (o i).2.2 y else ⊤) (p (i + 1)) := by
      intro i
      have h1 := hsuc (x i).1.1 (x i).1.2 (x i).2
      have h2 := (hx i).1
      rw [h2] at h1
      exact h1
    let a : ℕ → ℕ := fun i => τ (P (x i).1.1)
    let s : ℕ → ℕ := fun i => (x i).1.2
    have hrun : ∀ i, (p i).1.2 = drn s0 δ (fun i => (a i, s i)) i := by
      intro i
      induction i with
      | zero =>
        change (P (x 0).1.1).1.2 = _
        rw [show (x 0).1.1 = u0 from hx0, hu0']
        rfl
      | succ i ih => rw [(hnext i).1, drn, ← ih]; rfl
    have hbd : ∀ T : ℕ → ℕ, Sol (n + 1) n a s T → Bt (T 0) n
      → Str δ s0 e bad fun i => (a i, s i) := by
      intro T hs hb
      refine (hacc a s).mp ⟨fun i => bs (n + 1) (Bt (T i)), fun i => bs_lt _ _, ?_, ?_⟩
      · have hB : ∀ i, ∀ m < n + 1, Bt (bs (n + 1) (Bt (T i))) m ↔ Bt (T i) m :=
          fun i m hm => dg_bs hm
        have harg : ∀ m < n + 1, m.unpair.2 < n + 1 ∧ m.unpair.2.unpair.1 < n + 1 ∧
            m.unpair.2.unpair.2 < n + 1 := fun m hm =>
          ⟨(Nat.unpair_right_le m).trans_lt hm,
            ((Nat.unpair_left_le _).trans (Nat.unpair_right_le m)).trans_lt hm,
            ((Nat.unpair_right_le _).trans (Nat.unpair_right_le m)).trans_lt hm⟩
        refine ⟨fun m hm => ?_, fun i => ⟨fun m hm => ?_, fun m hm => ?_⟩, fun m hm => ?_⟩
        · rw [hB 0 m hm, hB 0 _ (harg m hm).2.2]
          exact hs.1 m hm
        · rw [hB i m hm, hB i _ (harg m hm).1, hB i _ (harg m hm).2.1, hB i _ (harg m hm).2.2]
          exact (hs.2.1 i).1 m hm
        · rw [hB i m hm, hB i _ (harg m hm).1, hB i _ (harg m hm).2.1, hB i _ (harg m hm).2.2,
            hB (i + 1) m hm, hB (i + 1) _ (harg m hm).1, hB (i + 1) _ (harg m hm).2.1,
            hB (i + 1) _ (harg m hm).2.2]
          exact (hs.2.1 i).2 m hm
        · refine (hs.2.2 m hm).mono fun i hi => ?_
          rw [Ful, hB i m hm, hB i _ (harg m hm).2.2]
          exact hi
      · exact (dg_bs (Nat.lt_succ_self n)).mpr hb
    have hstr := hbd T ⟨hT0.1, fun i => (hx i).2, hT⟩ hT0.2.1
    have hBinr : ∀ i j, (p i).2 (.inr j) = B := fun i j => (hP _).2 j
    refine lex_sound R p _ _ (.of_forall fun i => (hnext i).2) ?_
    rintro (t | j)
    · by_cases hfr : ∃ᶠ i in atTop, (p i).2 (.inl t) ≠ B
      · exact .inl (hfr.mono fun i hi => by simp only [ite_eq_right hi])
      · have hev : ∀ᶠ i in atTop, (p i).2 (.inl t) = B :=
          (not_frequently.mp hfr).mono fun i hi => not_not.mp hi
        by_cases hin : inert (n + 1) t ∧ (t : ℕ) ≠ 0
        · refine .inr ⟨fun i => c i t, (hev.and hc).mono fun i hi => ?_⟩
          have h1 := hi.2 t t.2 ((hOm' _ t t.2).mpr ⟨t.2, hin.1, hin.2, hi.1⟩)
          rw [hadC] at h1
          simp only [ite_eq_left hi.1, o, op, opt, Sum.elim_inl]
          rw [ite_eq_left hin, ite_eq_left hin.1]
          exact_mod_cast h1
        · refine .inr ⟨fun _ => 0, hev.mono fun i hi => ?_⟩
          simp only [ite_eq_left hi, o, op, opt, Sum.elim_inl]
          rw [ite_eq_right hin]
          simp
    · by_cases hbf : ∃ᶠ k in atTop, e (drn s0 δ (fun i => (a i, s i)) (k + 1)) = j ∧
          bad (drn s0 δ (fun i => (a i, s i)) (k + 1))
      · refine .inl ((hstr j hbf).mono fun i hi => ?_)
        rw [drn, ← hrun] at hi
        simp only [ite_eq_left (hBinr i j), o, op, opt, Sum.elim_inr]
        exact ite_eq_left hi
      · refine .inr ⟨fun _ => 0, (not_frequently.mp hbf).mono fun i hi => ?_⟩
        rw [drn, ← hrun] at hi
        simp only [ite_eq_left (hBinr i j), o, op, opt, Sum.elim_inr]
        have : ¬(e (δ (P (x i).1.1).1.2 (↑(τ (P (x i).1.1)), ↑(x i).1.2)) = j ∧
          bad (δ (P (x i).1.1).1.2 (↑(τ (P (x i).1.1)), ↑(x i).1.2))) := hi
        rw [ite_eq_right this]
        simp
  · refine ⟨UU, C, Om, L, H, J', Re, At, Su, u0, u0.2, fun t ht ht0 => ⟨?_, fun ho => ?_⟩,
      fun T hT h5 h6 => hI T ⟨h5, h6, hT⟩ hT, fun u hu => ⟨fun t ht ho => ?_, ?_⟩⟩
    · rw [hC' u0 t ht]
      simp only [C0, hu0', hq0, cf, dite_eq_left ht]
      split_ifs <;> simp_all
    · obtain ⟨_, _, _, h⟩ := (hOm' u0 t ht).mp ho
      rw [hu0', hq0] at h
      simp at h
      omega
    · obtain ⟨_, h1, h2, _⟩ := (hOm' ⟨u, hu⟩ t ht).mp ho
      exact ⟨h1, h2⟩
    · intro s hs hwf hus hup
      have eS := hSu' ⟨u, hu⟩ s hs
      have eA := hAt' ⟨u, hu⟩
      have eC := hC' ⟨u, hu⟩
      have eO := hOm' ⟨u, hu⟩
      have eU := hupC ⟨u, hu⟩ s
      simp only at eS eA eC eO eU
      have hlg : lg (n + 1) (P ⟨u, hu⟩).1.1 s := by
        refine ⟨hs, hwf, fun t ht ht0 hin => ?_, fun t ht hin => ?_⟩
        · have h1 := hus t ht ht0 fun ho => hin ((eO t ht).mp ho).2.1
          rw [eC t ht] at h1
          exact h1.trans (cf_noninert _ _ hin).le
        · have ht0 : t ≠ 0 := by
            rintro rfl
            exact hin (by simp [inert])
          have h1 := hup t ht hin
          rw [eU t ht ht0] at h1
          exact (up_noninert _ _ s hin).ge.trans h1
      have hok : ok ⟨u, hu⟩ s := by
        refine ⟨hlg, ?_⟩
        rintro (t | j)
        · simp only [op, opt, Sum.elim_inl]
          split_ifs with hin
          · by_cases hB : (P ⟨u, hu⟩).2 (.inl t) = B
            · rw [hB]
              have := us_le_K (n + 1) s t
              omega
            · have h1 := hus t t.2 hin.2 fun ho => hB ((eO t t.2).mp ho).2.2.2
              rw [eC t t.2] at h1
              exact h1.trans (cf_inert _ _ t.2 hin.1).le
          · exact Nat.zero_le _
        · rw [(hP _).2 j]
          simp only [op, opt, Sum.elim_inr]
          split_ifs <;> omega
      obtain ⟨h1, _⟩ := hsuc ⟨u, hu⟩ s hok
      rw [eS]
      refine ⟨(suc _ _).2, fun t ht ht0 ho => ?_, ?_⟩
      · rw [ne_eq, hOm' _ t ht] at ho
        rw [ne_eq, eO t ht, hC' _ t ht, eU t ht ht0]
        by_cases hin : inert (n + 1) t
        · have h2 : (P (suc ⟨u, hu⟩ s)).2 (.inl ⟨t, ht⟩) ≠ B := fun h => ho ⟨ht, hin, ht0, h⟩
          have h3 : (P (suc ⟨u, hu⟩ s)).2 (.inl ⟨t, ht⟩) = nv B ((P ⟨u, hu⟩).2 (.inl ⟨t, ht⟩))
              ((op ⟨u, hu⟩ s).2.1 (.inl ⟨t, ht⟩)) ((op ⟨u, hu⟩ s).2.2 (.inl ⟨t, ht⟩)) := by rw [h1]
          have h4 : (P ⟨u, hu⟩).2 (.inl ⟨t, ht⟩) ≠ B := fun h => h2 (by rw [h3, nv, ite_eq_left h])
          refine ⟨fun h => h4 h.2.2.2, ?_⟩
          have h5 := nv_coe (B := B) (p := (op ⟨u, hu⟩ s).2.1 (.inl ⟨t, ht⟩))
            (q := (op ⟨u, hu⟩ s).2.2 (.inl ⟨t, ht⟩)) h4
          rw [← h3] at h5
          simp only [op, opt, Sum.elim_inl] at h5
          rw [ite_eq_left ⟨hin, ht0⟩, ite_eq_left hin] at h5
          simp only [C0]
          rw [cf_inert _ _ ht hin, up, ite_eq_left hin, cf_inert _ _ ht hin, ad_cf]
          rcases min_choice (B : ℕ∞) (((P ⟨u, hu⟩).2 (.inl ⟨t, ht⟩) - us (n + 1) s t : ℕ) +
            (ad (n + 1) (cf (J := 0) (P ⟨u, hu⟩).1.1 fun _ => 0) s t : ℕ)) with h6 | h6
          · rw [h6] at h5
            norm_cast at h5
          · rw [h6] at h5
            norm_cast at h5
        · refine ⟨fun h => hin h.2.1, ?_⟩
          simp only [C0]
          rw [h1]
          exact cf_next (e := e) (bad := bad) hlg _ _ ht hin
      · have h2 := hR ⟨(⟨u, hu⟩, ⟨s, hs⟩), hok⟩
        rw [eA]
        exact h2

/-- Either player has a certificate. -/
private theorem sysC_or_envC (n : ℕ) : SysC n ∨ EnvC n := by
  obtain ⟨S, _, s0, δ, e, bad, J, hJ, hacc⟩ := exists_aut n
  by_cases h : ∃ β : Fin (Nt (n + 1)) ⊕ Fin J → ℕ, (∀ t, β (.inl t) = 0) ∧
      Win (Os (n + 1) J δ e bad) (fun _ => false, s0) β
  · obtain ⟨β, h1, h2⟩ := h
    exact .inl (sysC_of_win n hJ hacc β h1 h2)
  · push Not at h
    exact .inr (envC_of_not_win n hJ hacc h)

end EnvCompleteness

section Combinators

variable {α : Type} [Primcodable α]

private theorem pfst {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → β × γ} (h : Primrec f) :
    Primrec fun x => (f x).1 := Primrec.fst.comp h

private theorem psnd {β γ : Type} [Primcodable β] [Primcodable γ] {f : α → β × γ} (h : Primrec f) :
    Primrec fun x => (f x).2 := Primrec.snd.comp h

private theorem padd {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
  Primrec.nat_add.comp hf hg

private theorem psub {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x - g x :=
  Primrec.nat_sub.comp hf hg

private theorem pmul {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
  Primrec.nat_mul.comp hf hg

private theorem pdiv {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x / g x :=
  Primrec.nat_div.comp hf hg

private theorem pmod {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x % g x :=
  Primrec.nat_mod.comp hf hg

private theorem ppow {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
  Primrec fun x => f x ^ g x := by
  have h : Primrec fun x => Nat.rec (motive := fun _ => ℕ) 1 (fun _ y => y * f x) (g x) :=
    Primrec.nat_rec' hg (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (hf.comp Primrec.fst)).to₂
  refine h.of_eq fun x => ?_
  induction g x with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

private theorem ppair {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => Nat.pair (f x) (g x) := Primrec₂.natPair.comp hf hg

private theorem punp {f : α → ℕ} (hf : Primrec f) : Primrec fun x => (f x).unpair :=
  Primrec.unpair.comp hf

private theorem psum {b : α → ℕ} {f : α → ℕ → ℕ} (hb : Primrec b)
    (hf : Primrec fun p : α × ℕ => f p.1 p.2) :
    Primrec fun x => ∑ i ∈ Finset.range (b x), f x i := by
  have h : Primrec fun x => Nat.rec (motive := fun _ => ℕ) 0 (fun i y => y + f x i) (b x) :=
    Primrec.nat_rec' hb (Primrec.const 0)
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd)
        (hf.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))).to₂
  refine h.of_eq fun x => ?_
  induction b x with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem pite {P : α → Prop} [DecidablePred P] {f g : α → ℕ} (hP : PrimrecPred P)
    (hf : Primrec f) (hg : Primrec g) : Primrec fun x => if P x then f x else g x :=
  Primrec.ite hP hf hg

private theorem qeq {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
  PrimrecPred fun x => f x = g x :=
  Primrec.eq.comp hf hg

private theorem qle {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
  PrimrecPred fun x => f x ≤ g x :=
  Primrec.nat_le.comp hf hg

private theorem qlt {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
  PrimrecPred fun x => f x < g x :=
  Primrec.nat_lt.comp hf hg

private theorem qand {P Q : α → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun x => P x ∧ Q x := hP.and hQ

private theorem qor {P Q : α → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun x => P x ∨ Q x := hP.or hQ

private theorem qnot {P : α → Prop} (hP : PrimrecPred P) : PrimrecPred fun x => ¬P x := hP.not

private theorem qimp {P Q : α → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun x => P x → Q x :=
  (hP.not.or hQ).of_eq fun x => by tauto

private theorem qiff {P Q : α → Prop} (hP : PrimrecPred P) (hQ : PrimrecPred Q) :
    PrimrecPred fun x => P x ↔ Q x :=
  ((qimp hP hQ).and (qimp hQ hP)).of_eq fun x => by tauto

private theorem qall {b : α → ℕ} {P : α → ℕ → Prop} (hb : Primrec b)
    (hP : PrimrecPred fun p : α × ℕ => P p.1 p.2) : PrimrecPred fun x => ∀ i < b x, P x i := by
  classical
  have h : PrimrecPred fun x =>
      ∑ i ∈ Finset.range (b x), (if P x i then 0 else 1) = 0 :=
    qeq (psum hb (Primrec.ite hP (Primrec.const 0) (Primrec.const 1))) (Primrec.const 0)
  exact h.of_eq fun x => by simp

private theorem rprim {P : α → Prop} (h : PrimrecPred P) : REPred P := by
  classical
  obtain ⟨i, h⟩ := h
  exact ComputablePred.to_re ⟨i, h.to_comp⟩

private theorem rand {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) : REPred fun x => P x ∧ Q x :=
  MetaMathlibExt.REPred.and hP hQ

private theorem ror {P Q : α → Prop} (hP : REPred P) (hQ : REPred Q) : REPred fun x => P x ∨ Q x :=
  MetaMathlibExt.REPred.or hP hQ

private theorem rimp {P Q : α → Prop} (hP : PrimrecPred P) (hQ : REPred Q) :
  REPred fun x => P x → Q x :=
  (ror (rprim hP.not) hQ).of_eq fun x => by tauto

private theorem rex {P : α → ℕ → Prop} (hP : REPred fun p : α × ℕ => P p.1 p.2) :
    REPred fun x => ∃ i, P x i := MetaMathlibExt.REPred.exists hP

private theorem rall {b : α → ℕ} {P : α → ℕ → Prop} (hb : Primrec b)
    (hP : REPred fun p : α × ℕ => P p.1 p.2) : REPred fun x => ∀ i < b x, P x i :=
  (MetaMathlibExt.REPred.forall_mem hP (c := fun x => List.range (b x))
    (Primrec.list_range.comp hb)).of_eq fun x => by simp

end Combinators

section Computability

/-- Close goals about primitive recursive functions and predicates by their structure. -/
local macro "prr" : tactic => `(tactic| repeat' first
  | exact Primrec.const _
  | exact Primrec.id
  | assumption
  | exact Primrec.fst
  | exact Primrec.snd
  | apply pfst
  | apply psnd
  | apply punp
  | apply ppair
  | apply padd
  | apply psub
  | apply pmul
  | apply pdiv
  | apply pmod
  | apply ppow
  | apply psum
  | apply pite
  | apply qall
  | apply qand
  | apply qor
  | apply qiff
  | apply qnot
  | apply qimp
  | apply qeq
  | apply qlt
  | apply qle)

variable {α : Type} [Primcodable α]

private theorem pdg {b s k : α → ℕ} (hb : Primrec b) (hs : Primrec s) (hk : Primrec k) :
    Primrec fun x => dg (b x) (s x) (k x) := by
  unfold dg
  prr

private theorem pap {F i : α → ℕ} (hF : Primrec F) (hi : Primrec i) :
  Primrec fun x => ap (F x) (i x) :=
  pdg (pfst (punp hF)) (psnd (punp hF)) hi

private theorem pNt {K : α → ℕ} (hK : Primrec K) : Primrec fun x => Nt (K x) := by
  unfold Nt
  prr

private theorem qinert {K t : α → ℕ} (hK : Primrec K) (ht : Primrec t) :
    PrimrecPred fun x => inert (K x) (t x) := by
  unfold inert
  prr

private theorem pnx {K t : α → ℕ} (hK : Primrec K) (ht : Primrec t) :
  Primrec fun x => nx (K x) (t x) := by
  have hK' : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have h1 : Primrec fun p : α × ℕ => dg 2 (t p.1) (p.2 - K p.1) :=
    pdg (Primrec.const 2) (ht.comp Primrec.fst) (by prr)
  have h2 : Primrec fun p : α × ℕ => dg 2 (t p.1) p.2 :=
    pdg (Primrec.const 2) (ht.comp Primrec.fst) (by prr)
  have h3 : Primrec fun p : α × ℕ => dg 2 (t p.1) (p.2 - (K p.1 + 1) * K p.1) :=
    pdg (Primrec.const 2) (ht.comp Primrec.fst) (by prr)
  unfold nx mk
  prr

private theorem pst {K t : α → ℕ} (hK : Primrec K) (ht : Primrec t) :
  Primrec fun x => st (K x) (t x) := by
  unfold st
  prr

private theorem ptau {K s k : α → ℕ} (hK : Primrec K) (hs : Primrec s) (hk : Primrec k) :
    Primrec fun x => tau (K x) (s x) (k x) := pdg (pNt hK) hs hk

private theorem qrep {K s k : α → ℕ} (hK : Primrec K) (hs : Primrec s) (hk : Primrec k) :
    PrimrecPred fun x => rep (K x) (s x) (k x) := by
  have h1 : Primrec fun p : α × ℕ => dg 2 (tau (K p.1) (s p.1) (k p.1)) p.2 :=
    pdg (Primrec.const 2) (ptau (hK.comp Primrec.fst) (hs.comp Primrec.fst) (hk.comp Primrec.fst))
      Primrec.snd
  exact (qall hk (P := fun x i => dg 2 (tau (K x) (s x) (k x)) i = 0) (by prr)).of_eq
    fun x => by simp only [rep]

private theorem pus {K s t : α → ℕ} (hK : Primrec K) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun x => us (K x) (s x) (t x) := by
  have hK' : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have hs' : Primrec fun p : α × ℕ => s p.1 := hs.comp Primrec.fst
  have ht' : Primrec fun p : α × ℕ => t p.1 := ht.comp Primrec.fst
  have h1 := qrep hK' hs' Primrec.snd
  have h2 := pst hK' (ptau hK' hs' Primrec.snd)
  unfold us
  prr

private theorem prp {K s t : α → ℕ} (hK : Primrec K) (hs : Primrec s) (ht : Primrec t) :
    Primrec fun x => rp (K x) (s x) (t x) := by
  have hK' : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have hs' : Primrec fun p : α × ℕ => s p.1 := hs.comp Primrec.fst
  have ht' : Primrec fun p : α × ℕ => t p.1 := ht.comp Primrec.fst
  have h1 := qrep hK' hs' Primrec.snd
  have h2 := pnx hK' (ptau hK' hs' Primrec.snd)
  unfold rp
  prr

private theorem pad {K s t C u : α → ℕ} (hK : Primrec K) (hs : Primrec s) (ht : Primrec t)
    (hC : Primrec C) (hu : Primrec u) :
    Primrec fun x => ad (K x) (fun t => ap (C x) (Nat.pair (u x) t)) (s x) (t x) := by
  have hK' : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have hs' : Primrec fun p : α × ℕ => s p.1 := hs.comp Primrec.fst
  have ht' : Primrec fun p : α × ℕ => t p.1 := ht.comp Primrec.fst
  have h0 := prp hK hs ht
  have h1 := pNt hK
  have h2 := qinert hK' Primrec.snd
  have h3 := pnx hK' Primrec.snd
  have h4 := pus hK' hs' Primrec.snd
  have h5 : Primrec fun p : α × ℕ => ap (C p.1) (Nat.pair (u p.1) p.2) :=
    pap (hC.comp Primrec.fst) (ppair (hu.comp Primrec.fst) Primrec.snd)
  unfold ad
  prr

private theorem pup {K s t C u : α → ℕ} (hK : Primrec K) (hs : Primrec s) (ht : Primrec t)
    (hC : Primrec C) (hu : Primrec u) :
    Primrec fun x => up (K x) (fun t => ap (C x) (Nat.pair (u x) t)) (s x) (t x) := by
  have h0 := pad hK hs ht hC hu
  have h1 := qinert hK ht
  have h2 := pus hK hs ht
  have h3 := pap hC (ppair hu ht)
  unfold up
  prr

private theorem qwf {K s : α → ℕ} (hK : Primrec K) (hs : Primrec s) :
    PrimrecPred fun x => wf (K x) (s x) := by
  have hK1 : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have hs1 : Primrec fun p : α × ℕ => s p.1 := hs.comp Primrec.fst
  have hK2 : Primrec fun p : (α × ℕ) × ℕ => K p.1.1 := hK1.comp Primrec.fst
  have hs2 : Primrec fun p : (α × ℕ) × ℕ => s p.1.1 := hs1.comp Primrec.fst
  have h1 := pdg (Primrec.const 2) (ptau hK1 hs1 Primrec.snd) Primrec.snd
  have h2 := ptau hK2 hs2 (pfst Primrec.id |> psnd)
  have h3 := ptau hK2 hs2 Primrec.snd
  have h4 := pdg (Primrec.const 2) h2 Primrec.snd
  unfold wf
  prr

private theorem qBt {T m : α → ℕ} (hT : Primrec T) (hm : Primrec m) :
  PrimrecPred fun x => Bt (T x) (m x) :=
  qeq (pdg (Primrec.const 2) hT hm) (Primrec.const 1)

private theorem qSta {K n T a s : α → ℕ} (hK : Primrec K) (hn : Primrec n) (hT : Primrec T)
    (ha : Primrec a) (hs : Primrec s) : PrimrecPred fun x => Sta (K x) (n x) (T x) (a x) (s x) := by
  have hK' : Primrec fun p : α × ℕ => K p.1 := hK.comp Primrec.fst
  have hs' : Primrec fun p : α × ℕ => s p.1 := hs.comp Primrec.fst
  have hT' : Primrec fun p : α × ℕ => T p.1 := hT.comp Primrec.fst
  have ha' : Primrec fun p : α × ℕ => a p.1 := ha.comp Primrec.fst
  have m1 := psnd (punp (@Primrec.snd α ℕ _ _))
  have m2 := pfst (punp m1)
  have m3 := psnd (punp m1)
  have b0 := qBt hT' Primrec.snd
  have b1 := qBt hT' m1
  have b2 := qBt hT' m2
  have b3 := qBt hT' m3
  have h1 := pdg (Primrec.const 2) ha' m1
  have h2 : Primrec fun p : α × ℕ => dg 2 (tau (K p.1) (s p.1) p.2.unpair.2.unpair.1)
      (p.2.unpair.2.unpair.2.unpair.1 * K p.1 + p.2.unpair.2.unpair.2.unpair.2) :=
    pdg (Primrec.const 2) (ptau hK' hs' m2)
      (padd (pmul (pfst (punp m3)) hK') (psnd (punp m3)))
  have h3 : Primrec fun p : α × ℕ => dg 2 (tau (K p.1) (s p.1) p.2.unpair.2.unpair.1)
      ((K p.1 + 1) * K p.1 + p.2.unpair.2.unpair.2) :=
    pdg (Primrec.const 2) (ptau hK' hs' m2)
      (padd (pmul (padd hK' (Primrec.const 1)) hK') m3)
  have t := pfst (punp (@Primrec.snd α ℕ _ _))
  have c := fun k : ℕ => Primrec.const (α := α × ℕ) k
  exact qall (padd hn (Primrec.const 1)) (qand (qimp (qeq t (c 0)) (qiff b0 (qeq h1 (c 1))))
    (qand (qimp (qor (qeq t (c 1)) (qle (c 10) t)) b0)
    (qand (qimp (qeq t (c 2)) (qiff b0 (qeq h2 (c 1))))
    (qand (qimp (qeq t (c 3)) (qiff b0 (qeq h3 (c 1))))
    (qand (qimp (qeq t (c 4)) (qiff b0 (qnot b1)))
      (qimp (qeq t (c 5)) (qiff b0 (qand b2 b3))))))))

private theorem qTrs {n T T' : α → ℕ} (hn : Primrec n) (hT : Primrec T) (hT1 : Primrec T') :
    PrimrecPred fun x => Trs (n x) (T x) (T' x) := by
  have hT' : Primrec fun p : α × ℕ => T p.1 := hT.comp Primrec.fst
  have hT1' : Primrec fun p : α × ℕ => T' p.1 := hT1.comp Primrec.fst
  have m1 := psnd (punp (@Primrec.snd α ℕ _ _))
  have m2 := pfst (punp m1)
  have m3 := psnd (punp m1)
  have b0 := qBt hT' Primrec.snd
  have b1 := qBt hT' m1
  have b2 := qBt hT' m2
  have b3 := qBt hT' m3
  have c0 := qBt hT1' Primrec.snd
  have c1 := qBt hT1' m1
  have c2 := qBt hT1' m2
  have c3 := qBt hT1' m3
  unfold Trs
  prr

private theorem qIni {n T : α → ℕ} (hn : Primrec n) (hT : Primrec T) :
    PrimrecPred fun x => Ini (n x) (T x) := by
  have hT' : Primrec fun p : α × ℕ => T p.1 := hT.comp Primrec.fst
  have m3 : Primrec fun p : α × ℕ => p.2.unpair.2.unpair.2 := by prr
  have b0 := qBt hT' Primrec.snd
  have b3 := qBt hT' m3
  unfold Ini
  prr

private theorem qisf {n Om u T c : α → ℕ} (hn : Primrec n) (hOm : Primrec Om) (hu : Primrec u)
    (hT : Primrec T) (hc : Primrec c) :
      PrimrecPred fun x => isf (n x) (Om x) (u x) (T x) (c x) := by
  have b0 := qBt hT hc
  have m3 : Primrec fun x => (c x).unpair.2.unpair.2 := by prr
  have b3 := qBt hT m3
  have h1 : Primrec fun x => ap (Om x) (Nat.pair (u x) (c x - (n x + 1))) := pap hOm (by prr)
  unfold isf Ful
  prr

private theorem plm {L j u T c : α → ℕ} (hL : Primrec L) (hj : Primrec j) (hu : Primrec u)
    (hT : Primrec T) (hc : Primrec c) : Primrec fun x => lm (L x) (j x) (u x) (T x) (c x) :=
  pap hL (by prr)

private theorem pht {H j u T : α → ℕ} (hH : Primrec H) (hj : Primrec j) (hu : Primrec u)
    (hT : Primrec T) : Primrec fun x => ht (H x) (j x) (u x) (T x) := pap hH (by prr)

private theorem pprc {K n Om u s c : α → ℕ} (hK : Primrec K) (hn : Primrec n) (hOm : Primrec Om)
    (hu : Primrec u) (hs : Primrec s) (hc : Primrec c) :
    Primrec fun x => prc (K x) (n x) (Om x) (u x) (s x) (c x) := by
  have h1 : Primrec fun x => ap (Om x) (Nat.pair (u x) (c x - (n x + 1))) := pap hOm (by prr)
  have h2 : Primrec fun x => us (K x) (s x) (c x - (n x + 1)) := pus hK hs (by prr)
  unfold prc
  prr

private theorem ppoc {K n C u s c : α → ℕ} (hK : Primrec K) (hn : Primrec n) (hC : Primrec C)
    (hu : Primrec u) (hs : Primrec s) (hc : Primrec c) :
    Primrec fun x => poc (K x) (n x) (C x) (u x) (s x) (c x) := by
  have h2 : Primrec fun x => ad (K x) (fun t => ap (C x) (Nat.pair (u x) t)) (s x)
      (c x - (n x + 1)) := pad hK hs (by prr) hC hu
  unfold poc
  prr

private theorem qTig {K n C Om L H j u T s u' T' k : α → ℕ} (hK : Primrec K) (hn : Primrec n)
    (hC : Primrec C) (hOm : Primrec Om) (hL : Primrec L) (hH : Primrec H) (hj : Primrec j)
    (hu : Primrec u) (hT : Primrec T) (hs : Primrec s) (hu' : Primrec u') (hT' : Primrec T')
    (hk : Primrec k) : PrimrecPred fun x => Tig (K x) (n x) (C x) (Om x) (L x) (H x) (j x) (u x)
      (T x) (s x) (u' x) (T' x) (k x) := by
  have g := @Primrec.fst α ℕ _ _
  have h1 := plm (hL.comp g) (hj.comp g) (hu.comp g) (hT.comp g) Primrec.snd
  have h2 := plm (hL.comp g) (hj.comp g) (hu'.comp g) (hT'.comp g) Primrec.snd
  have h3 := qisf (hn.comp g) (hOm.comp g) (hu.comp g) (hT.comp g) Primrec.snd
  have h4 := ppoc (hK.comp g) (hn.comp g) (hC.comp g) (hu.comp g) (hs.comp g) Primrec.snd
  have h5 := pprc (hK.comp g) (hn.comp g) (hOm.comp g) (hu.comp g) (hs.comp g) Primrec.snd
  have h6 := pht hH hj hu hT
  have h7 := pht hH hj hu' hT'
  have h8 := pNt hK
  unfold Tig
  prr

private theorem rLx {K n C Om L H J u T s u' T' : α → ℕ} (hK : Primrec K) (hn : Primrec n)
    (hC : Primrec C) (hOm : Primrec Om) (hL : Primrec L) (hH : Primrec H) (hJ : Primrec J)
    (hu : Primrec u) (hT : Primrec T) (hs : Primrec s) (hu' : Primrec u') (hT' : Primrec T') :
    REPred fun x => Lx (K x) (n x) (C x) (Om x) (L x) (H x) (J x) (u x) (T x) (s x) (u' x)
      (T' x) := by
  have g := @Primrec.fst α ℕ _ _
  have g2 : Primrec fun p : (α × ℕ) × ℕ => p.1.1 := by prr
  have h1 := qTig (hK.comp g) (hn.comp g) (hC.comp g) (hOm.comp g) (hL.comp g) (hH.comp g)
    Primrec.snd (hu.comp g) (hT.comp g) (hs.comp g) (hu'.comp g) (hT'.comp g) (Primrec.const 1)
  have h2 := qTig (hK.comp g2) (hn.comp g2) (hC.comp g2) (hOm.comp g2) (hL.comp g2) (hH.comp g2)
    Primrec.snd (hu.comp g2) (hT.comp g2) (hs.comp g2) (hu'.comp g2) (hT'.comp g2)
    (Primrec.const 0)
  have hJ' := hJ.comp g
  unfold Lx
  refine rex (rprim (qand (qlt Primrec.snd hJ') (qand h1 ?_)))
  exact qall Primrec.snd h2

private theorem rEch {K n C Om L H J Re u a s u' : α → ℕ} (hK : Primrec K) (hn : Primrec n)
    (hC : Primrec C) (hOm : Primrec Om) (hL : Primrec L) (hH : Primrec H) (hJ : Primrec J)
    (hRe : Primrec Re) (hu : Primrec u) (ha : Primrec a) (hs : Primrec s) (hu' : Primrec u') :
    REPred fun x => Ech (K x) (n x) (C x) (Om x) (L x) (H x) (J x) (Re x) (u x) (a x) (s x)
      (u' x) := by
  have g : Primrec fun p : (α × ℕ) × ℕ => p.1.1 := by prr
  have t1 : Primrec fun p : (α × ℕ) × ℕ => p.1.2 := by prr
  have t2 : Primrec fun p : (α × ℕ) × ℕ => p.2 := by prr
  have h1 := rLx (hK.comp g) (hn.comp g) (hC.comp g) (hOm.comp g) (hL.comp g) (hH.comp g)
    (hJ.comp g) (hu.comp g) t1 (hs.comp g) (hu'.comp g) t2
  have h2 := qSta (hK.comp g) (hn.comp g) t1 (ha.comp g) (hs.comp g)
  have h3 := qTrs (hn.comp g) t1 t2
  have h4 := pap (hRe.comp g) (ppair (hu.comp g) t1)
  have h5 := pap (hRe.comp g) (ppair (hu'.comp g) t2)
  have hn' := hn.comp (@Primrec.fst α ℕ _ _)
  unfold Ech
  refine rall (by prr) (rall (b := fun p : α × ℕ => 2 ^ (n p.1 + 1)) (by prr) ?_)
  exact rimp (qeq h4 (Primrec.const 1)) (rimp h2 (rimp h3 (rand (rprim (qeq h5
    (Primrec.const 1))) h1)))

end Computability

section Certificates

private theorem re_sysC : REPred SysC := by
  let X := (((((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have n0 : Primrec fun p :
    X => p.1.1.1.1.1.1.1.1.1 :=
    pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id)))))))))
  have U : Primrec fun p : X => p.1.1.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id)))))))))
  have C : Primrec fun p : X => p.1.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))))
  have L : Primrec fun p : X => p.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id)))))))
  have H : Primrec fun p : X => p.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))
  have J : Primrec fun p : X => p.1.1.1.1.2 := psnd (pfst (pfst (pfst (pfst (Primrec.id)))))
  have Re : Primrec fun p : X => p.1.1.1.2 := psnd (pfst (pfst (pfst (Primrec.id))))
  have Mv : Primrec fun p : X => p.1.1.2 := psnd (pfst (pfst (Primrec.id)))
  have Su : Primrec fun p : X => p.1.2 := psnd (pfst (Primrec.id))
  have u0 : Primrec fun p : X => p.2 := psnd (Primrec.id)
  have k1 := padd n0 (Primrec.const 1)
  have g := @Primrec.fst X ℕ _ _
  have y := @Primrec.snd X ℕ _ _
  have g2 : Primrec fun p : (X × ℕ) × ℕ => p.1.1 := pfst (pfst (Primrec.id))
  have a2 : Primrec fun p : (X × ℕ) × ℕ => p.1.2 := psnd (pfst (Primrec.id))
  have b2 : Primrec fun p : (X × ℕ) × ℕ => p.2 := psnd (Primrec.id)
  have g3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.1.1 := pfst (pfst (pfst (Primrec.id)))
  have a3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.1.2 := psnd (pfst (pfst (Primrec.id)))
  have b3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.2 := psnd (pfst (Primrec.id))
  have c3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.2 := psnd (Primrec.id)
  have s2 := pap (Mv.comp g2) (ppair a2 b2)
  have v2 := pap (Su.comp g2) (ppair a2 b2)
  have s3 := pap (Mv.comp g3) (ppair a3 b3)
  have v3 := pap (Su.comp g3) (ppair a3 b3)
  have z := fun k : ℕ => Primrec.const (α := X × ℕ) k
  have z3 := fun k : ℕ => Primrec.const (α := ((X × ℕ) × ℕ) × ℕ) k
  unfold SysC
  refine rex (rex (rex (rex (rex (rex (rex (rex (rex ?_))))))))
  refine rand (rprim (qlt u0 U)) (rand (rprim ?_) (rand (rprim ?_) ?_))
  · exact qall (pNt k1) (qimp (qnot (qeq y (z 0))) (qeq (pap (C.comp g) (ppair (u0.comp g) y))
    (z 0)))
  · exact qall (ppow (Primrec.const 2) k1) (qimp (qIni (n0.comp g) y) (qimp (qnot (qBt y
    (n0.comp g)))
      (qeq (pap (Re.comp g) (ppair (u0.comp g) y)) (z 1))))
  · refine rall U (rall (ppow (z 2) (k1.comp g)) ?_)
    refine rand (rprim (qlt s2 (ppow (pNt (k1.comp g2)) (k1.comp g2)))) (rand (rprim (qlt v2
      (U.comp g2)))
      (rand (rprim (qwf (k1.comp g2) s2)) (rand (rprim ?_) (rand (rprim ?_) ?_))))
    · exact qall (pNt (k1.comp g2)) (qimp (qnot (qeq c3 (z3 0)))
        (qle (pus (k1.comp g3) s3 c3) (pap (C.comp g3) (ppair a3 c3))))
    · exact qall (pNt (k1.comp g2)) (qimp (qnot (qeq c3 (z3 0)))
        (qle (pap (C.comp g3) (ppair v3 c3)) (pup (k1.comp g3) s3 c3 (C.comp g3) a3)))
    · exact rEch (k1.comp g2) (n0.comp g2) (C.comp g2) (Primrec.const 0) (L.comp g2) (H.comp g2)
        (J.comp g2) (Re.comp g2) a2 b2 s2 v2

private theorem re_envC : REPred EnvC := by
  let X := ((((((((((ℕ × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ) × ℕ)
  have n0 : Primrec fun p :
    X => p.1.1.1.1.1.1.1.1.1.1 :=
    pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))))))
  have U : Primrec fun p : X => p.1.1.1.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))))))
  have C : Primrec fun p : X => p.1.1.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id)))))))))
  have Om : Primrec fun p :
    X => p.1.1.1.1.1.1.1.2 := psnd (pfst (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))))
  have L : Primrec fun p : X => p.1.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (pfst (Primrec.id)))))))
  have H : Primrec fun p : X => p.1.1.1.1.1.2 :=
    psnd (pfst (pfst (pfst (pfst (pfst (Primrec.id))))))
  have J : Primrec fun p : X => p.1.1.1.1.2 := psnd (pfst (pfst (pfst (pfst (Primrec.id)))))
  have Re : Primrec fun p : X => p.1.1.1.2 := psnd (pfst (pfst (pfst (Primrec.id))))
  have At : Primrec fun p : X => p.1.1.2 := psnd (pfst (pfst (Primrec.id)))
  have Su : Primrec fun p : X => p.1.2 := psnd (pfst (Primrec.id))
  have u0 : Primrec fun p : X => p.2 := psnd (Primrec.id)
  have k1 := padd n0 (Primrec.const 1)
  have g := @Primrec.fst X ℕ _ _
  have y := @Primrec.snd X ℕ _ _
  have g2 : Primrec fun p : (X × ℕ) × ℕ => p.1.1 := pfst (pfst (Primrec.id))
  have a2 : Primrec fun p : (X × ℕ) × ℕ => p.1.2 := psnd (pfst (Primrec.id))
  have b2 : Primrec fun p : (X × ℕ) × ℕ => p.2 := psnd (Primrec.id)
  have g3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.1.1 := pfst (pfst (pfst (Primrec.id)))
  have a3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.1.2 := psnd (pfst (pfst (Primrec.id)))
  have b3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.1.2 := psnd (pfst (Primrec.id))
  have c3 : Primrec fun p : ((X × ℕ) × ℕ) × ℕ => p.2 := psnd (Primrec.id)
  have v2 := pap (Su.comp g2) (ppair a2 b2)
  have v3 := pap (Su.comp g3) (ppair a3 b3)
  have z := fun k : ℕ => Primrec.const (α := X × ℕ) k
  have z2 := fun k : ℕ => Primrec.const (α := (X × ℕ) × ℕ) k
  have z3 := fun k : ℕ => Primrec.const (α := ((X × ℕ) × ℕ) × ℕ) k
  unfold EnvC
  refine rex (rex (rex (rex (rex (rex (rex (rex (rex (rex ?_)))))))))
  refine rand (rprim (qlt u0 U)) (rand (rprim ?_) (rand (rprim ?_) ?_))
  · exact qall (pNt k1) (qimp (qnot (qeq y (z 0)))
      (qand (qeq (pap (C.comp g) (ppair (u0.comp g) y)) (z 0))
        (qnot (qeq (pap (Om.comp g) (ppair (u0.comp g) y)) (z 1)))))
  · exact qall (ppow (Primrec.const 2) k1) (qimp (qIni (n0.comp g) y) (qimp (qBt y (n0.comp g))
      (qeq (pap (Re.comp g) (ppair (u0.comp g) y)) (z 1))))
  · refine rall U (rand (rprim ?_) (rall (ppow (pNt (k1.comp g)) (k1.comp g))
      (rimp (qwf (k1.comp g2) b2) (rimp ?_ (rimp ?_ (rand (rprim (qlt v2 (U.comp g2)))
        (rand (rprim ?_) ?_)))))))
    · exact qall (pNt (k1.comp g)) (qimp (qeq (pap (Om.comp g2) (ppair a2 b2)) (z2 1))
        (qand (qinert (k1.comp g2) b2) (qnot (qeq b2 (z2 0)))))
    · exact qall (pNt (k1.comp g2)) (qimp (qnot (qeq c3 (z3 0)))
        (qimp (qnot (qeq (pap (Om.comp g3) (ppair a3 c3)) (z3 1)))
          (qle (pus (k1.comp g3) b3 c3) (pap (C.comp g3) (ppair a3 c3)))))
    · exact qall (pNt (k1.comp g2)) (qimp (qnot (qinert (k1.comp g3) c3))
        (qle (pup (k1.comp g3) b3 c3 (C.comp g3) a3) (z3 1)))
    · exact qall (pNt (k1.comp g2)) (qimp (qnot (qeq c3 (z3 0)))
        (qimp (qnot (qeq (pap (Om.comp g3) (ppair v3 c3)) (z3 1)))
          (qand (qnot (qeq (pap (Om.comp g3) (ppair a3 c3)) (z3 1)))
            (qeq (pap (C.comp g3) (ppair v3 c3)) (pup (k1.comp g3) b3 c3 (C.comp g3) a3)))))
    · exact rEch (k1.comp g2) (n0.comp g2) (C.comp g2) (Om.comp g2) (L.comp g2) (H.comp g2)
        (J.comp g2) (Re.comp g2) a2 (pap (At.comp g2) a2) b2 v2

end Certificates

private def ValidPastCode (n : ℕ) : Prop :=
  ∃ φ : GameFormula, codeFormula φ = n ∧ φ.InFragment pastFragment ∧ φ.SingleSided ∧
    environmentBooleansOnly φ

private abbrev leftField (n : ℕ) := n.unpair.1

private abbrev rightField (n : ℕ) := n.unpair.2

private def checkNode (prior : ℕ → Bool) (tag p : ℕ) : Bool :=
  if tag = 0 then p % 2 == 0
  else if tag = 1 then p == 0
  else if tag = 2 then (leftField p % 2 == 1) && (rightField (rightField p) % 2 == 1)
  else if tag = 3 then
    let tail := rightField p
    let args := rightField tail
    let guardAndName := rightField args
    (leftField p == 1) && ((leftField tail == 0) || (leftField tail == 1)) &&
      (leftField args % 2 == 1) && (leftField guardAndName == codeFormula .top) &&
      (rightField guardAndName % 2 == 1)
  else if tag = 4 ∨ tag = 6 ∨ tag = 7 then prior p
  else if tag = 5 ∨ tag = 8 ∨ tag = 9 then prior (leftField p) && prior (rightField p)
  else false

private theorem owner_left (n : ℕ) : Equiv.natSumNatEquivNat (.inl n) = 2 * n := by
  rfl

private theorem owner_right (n : ℕ) : Equiv.natSumNatEquivNat (.inr n) = 2 * n + 1 := by
  rfl

private theorem child_lt {tag p : ℕ} (h : 0 < tag) : p < Nat.pair tag p :=
  (Nat.right_le_pair 0 p).trans_lt (Nat.pair_lt_pair_left p h)

private theorem checkNode_sound {prior : ℕ → Bool} {tag p : ℕ}
    (earlier : ∀ m < Nat.pair tag p, prior m = true → ValidPastCode m)
    (h : checkNode prior tag p = true) : ValidPastCode (Nat.pair tag p) := by
  have leftChild (ht : 0 < tag) := (Nat.unpair_left_le p).trans_lt (child_lt ht)
  have rightChild (ht : 0 < tag) := (Nat.unpair_right_le p).trans_lt (child_lt ht)
  by_cases ht : tag ≤ 9
  · interval_cases tag
    · have hp : p % 2 = 0 := by simpa [checkNode] using h
      refine ⟨.atom (.inl (p / 2)), ?_, trivial, trivial, rfl⟩
      simp only [codeFormula, owner_left, Nat.pair_eq_pair, true_and]
      omega
    · have hp : p = 0 := by simpa [checkNode] using h
      subst p
      exact ⟨.top, rfl, trivial, trivial, trivial⟩
    · obtain ⟨hx, hy⟩ :
          leftField p % 2 = 1 ∧ rightField (rightField p) % 2 = 1 := by
        simpa [checkNode] using h
      let x := leftField p
      let j := leftField (rightField p)
      let y := rightField (rightField p)
      have hex : 2 * (x / 2) + 1 = x := by dsimp [x]; omega
      have hey : 2 * (y / 2) + 1 = y := by dsimp [y]; omega
      refine ⟨.offsetEq (.inr (x / 2)) (Equiv.intEquivNat.symm j) (.inr (y / 2)),
        ?_, trivial, ⟨trivial, trivial⟩, trivial⟩
      simp only [codeFormula, owner_right, hex, hey, Equiv.apply_symm_apply]
      have hjy : Nat.pair j y = rightField p := Nat.pair_unpair _
      rw [hjy, show Nat.pair x (rightField p) = p from Nat.pair_unpair _]
    · let tail := rightField p
      let args := rightField tail
      let guardAndName := rightField args
      have hh : (((leftField p = 1 ∧ (leftField tail = 0 ∨ leftField tail = 1)) ∧
          leftField args % 2 = 1) ∧ leftField guardAndName = codeFormula .top) ∧
          rightField guardAndName % 2 = 1 := by
        simpa [checkNode, tail, args, guardAndName] using h
      obtain ⟨⟨⟨⟨hd, hc⟩, hx⟩, hg⟩, hy⟩ := hh
      let c : Comparison := if leftField tail = 0 then .equal else .different
      have hc' : (if c = .different then 1 else 0) = leftField tail := by
        rcases hc with h0 | h1 <;> simp [c, *]
      let x := leftField args
      let y := rightField guardAndName
      have hex : 2 * (x / 2) + 1 = x := by dsimp [x]; omega
      have hey : 2 * (y / 2) + 1 = y := by dsimp [y]; omega
      refine ⟨.obligation .past c (.inr (x / 2)) .top (.inr (y / 2)), ?_,
        ⟨fun _ => rfl, fun h => Bool.noConfusion h, fun h => Bool.noConfusion h,
          fun _ => rfl, trivial⟩, ⟨trivial, trivial, trivial⟩, trivial⟩
      have hguard : Nat.pair (codeFormula .top) y = guardAndName :=
        hg ▸ Nat.pair_unpair guardAndName
      have hargs : Nat.pair x guardAndName = args := Nat.pair_unpair args
      have htail : Nat.pair (leftField tail) args = tail := Nat.pair_unpair tail
      have hp : Nat.pair 1 tail = p := hd ▸ Nat.pair_unpair p
      simp only [codeFormula, owner_right, hc', hex, hey]
      change Nat.pair 3 (Nat.pair 1
        (Nat.pair (leftField tail) (Nat.pair x (Nat.pair (codeFormula .top) y)))) = Nat.pair 3 p
      rw [hguard, hargs, htail, hp]
    · obtain ⟨f, rfl, hf, hs, hb⟩ :=
        earlier p (child_lt (by decide)) (by simpa [checkNode] using h)
      exact ⟨.neg f, rfl, hf, hs, hb⟩
    · obtain ⟨hl, hr⟩ : prior (leftField p) = true ∧ prior (rightField p) = true := by
        simpa [checkNode] using h
      obtain ⟨f, hf, hff, hfs, hfb⟩ := earlier _ (leftChild (by decide)) hl
      obtain ⟨g, hg, hgf, hgs, hgb⟩ := earlier _ (rightChild (by decide)) hr
      exact ⟨.conj f g, by simp [codeFormula, hf, hg], ⟨hff, hgf⟩, ⟨hfs, hgs⟩, ⟨hfb, hgb⟩⟩
    · obtain ⟨f, rfl, hf, hs, hb⟩ :=
        earlier p (child_lt (by decide)) (by simpa [checkNode] using h)
      exact ⟨.next f, rfl, hf, hs, hb⟩
    · obtain ⟨f, rfl, hf, hs, hb⟩ :=
        earlier p (child_lt (by decide)) (by simpa [checkNode] using h)
      exact ⟨.prev f, rfl, hf, hs, hb⟩
    · obtain ⟨hl, hr⟩ : prior (leftField p) = true ∧ prior (rightField p) = true := by
        simpa [checkNode] using h
      obtain ⟨f, hf, hff, hfs, hfb⟩ := earlier _ (leftChild (by decide)) hl
      obtain ⟨g, hg, hgf, hgs, hgb⟩ := earlier _ (rightChild (by decide)) hr
      exact ⟨.until f g, by simp [codeFormula, hf, hg], ⟨hff, hgf⟩, ⟨hfs, hgs⟩, ⟨hfb, hgb⟩⟩
    · obtain ⟨hl, hr⟩ : prior (leftField p) = true ∧ prior (rightField p) = true := by
        simpa [checkNode] using h
      obtain ⟨f, hf, hff, hfs, hfb⟩ := earlier _ (leftChild (by decide)) hl
      obtain ⟨g, hg, hgf, hgs, hgb⟩ := earlier _ (rightChild (by decide)) hr
      exact ⟨.since f g, by simp [codeFormula, hf, hg], ⟨hff, hgf⟩, ⟨hfs, hgs⟩, ⟨hfb, hgb⟩⟩
  · have hn (k : ℕ) (hk : k ≤ 9) : tag ≠ k := by omega
    simp [checkNode, hn 0 (by decide), hn 1 (by decide), hn 2 (by decide), hn 3 (by decide),
      hn 4 (by decide), hn 5 (by decide), hn 6 (by decide), hn 7 (by decide),
      hn 8 (by decide), hn 9 (by decide)] at h

private theorem checkNode_complete {prior : ℕ → Bool} {φ : GameFormula}
    (earlier : ∀ m < codeFormula φ, ValidPastCode m → prior m = true)
    (hf : φ.InFragment pastFragment) (hs : φ.SingleSided) (hb : environmentBooleansOnly φ) :
    checkNode prior (leftField (codeFormula φ)) (rightField (codeFormula φ)) = true := by
  have accept (p : GameFormula) (hp : codeFormula p < codeFormula φ)
      (hpf : p.InFragment pastFragment) (hps : p.SingleSided)
      (hpb : environmentBooleansOnly p) : prior (codeFormula p) = true :=
    earlier _ hp ⟨p, rfl, hpf, hps, hpb⟩
  cases φ with
  | atom x =>
    cases x with
    | inl n => simp [codeFormula, checkNode, owner_left, leftField, rightField, Nat.unpair_pair]
    | inr n => cases hb
  | top => simp [codeFormula, checkNode, leftField, rightField]
  | offsetEq x j y =>
    obtain ⟨hx, hy⟩ := hs
    cases x <;> cases y
    all_goals first | exact False.elim hx | exact False.elim hy |
      simp [codeFormula, checkNode, owner_right, leftField, rightField, Nat.unpair_pair]
  | obligation d c x p y =>
    have hd : d = .past := hf.2.2.2.1 rfl
    have hp : p = .top := hf.1 rfl
    subst d
    subst p
    obtain ⟨hx, hy, _⟩ := hs
    cases x <;> cases y
    all_goals first | exact False.elim hx | exact False.elim hy |
      (cases c <;>
        simp [codeFormula, checkNode, owner_right, leftField, rightField, Nat.unpair_pair])
  | neg f =>
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode] using accept f (child_lt (by decide)) hf hs hb
  | next f =>
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode] using accept f (child_lt (by decide)) hf hs hb
  | prev f =>
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode] using accept f (child_lt (by decide)) hf hs hb
  | conj f g =>
    have h := child_lt (tag := 5) (p := Nat.pair (codeFormula f) (codeFormula g)) (by decide)
    have hl := accept f ((Nat.left_le_pair _ _).trans_lt h) hf.1 hs.1 hb.1
    have hr := accept g ((Nat.right_le_pair _ _).trans_lt h) hf.2 hs.2 hb.2
    have hboth : (prior (codeFormula f) && prior (codeFormula g)) = true := by simp [hl, hr]
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode, leftField, rightField, Nat.unpair_pair] using hboth
  | «until» f g =>
    have h := child_lt (tag := 8) (p := Nat.pair (codeFormula f) (codeFormula g)) (by decide)
    have hl := accept f ((Nat.left_le_pair _ _).trans_lt h) hf.1 hs.1 hb.1
    have hr := accept g ((Nat.right_le_pair _ _).trans_lt h) hf.2 hs.2 hb.2
    have hboth : (prior (codeFormula f) && prior (codeFormula g)) = true := by simp [hl, hr]
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode, leftField, rightField, Nat.unpair_pair] using hboth
  | «since» f g =>
    have h := child_lt (tag := 9) (p := Nat.pair (codeFormula f) (codeFormula g)) (by decide)
    have hl := accept f ((Nat.left_le_pair _ _).trans_lt h) hf.1 hs.1 hb.1
    have hr := accept g ((Nat.right_le_pair _ _).trans_lt h) hf.2 hs.2 hb.2
    have hboth : (prior (codeFormula f) && prior (codeFormula g)) = true := by simp [hl, hr]
    simp only [codeFormula, leftField, rightField, Nat.unpair_pair]
    simpa [checkNode, leftField, rightField, Nat.unpair_pair] using hboth

private def checkStep (i : ℕ) (earlier : List Bool) : Bool :=
  checkNode (fun j => earlier[j]?.getD false) (leftField i) (rightField i)

private def tabulate {α : Type*} (step : ℕ → List α → α) : ℕ → List α
  | 0 => []
  | i + 1 =>
    let entries := tabulate step i
    entries ++ [step i entries]

private theorem tabulate_length {α : Type*} (step : ℕ → List α → α) (i : ℕ) :
    (tabulate step i).length = i := by
  induction i <;> simp_all [tabulate]

private theorem tabulate_lookup {α : Type*} (step : ℕ → List α → α) {i j : ℕ} (h : j < i) :
    (tabulate step i)[j]? = some (step j (tabulate step j)) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [tabulate, List.getElem?_append, tabulate_length]
    by_cases hj : j < i
    · simpa [hj] using ih hj
    · have he : j = i := by omega
      subst j
      simp

private abbrev checkTable := tabulate checkStep

private theorem checkTable_correct (i : ℕ) :
    checkStep i (checkTable i) = true ↔ ValidPastCode i := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let prior (j : ℕ) := (checkTable i)[j]?.getD false
    have hprior (j : ℕ) (hj : j < i) : prior j = true ↔ ValidPastCode j := by
      simpa [prior, tabulate_lookup checkStep hj] using ih j hj
    change checkNode prior (leftField i) (rightField i) = true ↔ ValidPastCode i
    constructor
    · intro h
      have hi : Nat.pair (leftField i) (rightField i) = i := Nat.pair_unpair i
      rw [← hi]
      exact checkNode_sound (fun j hj => (hprior j (hi ▸ hj)).1) h
    · rintro ⟨φ, rfl, hf, hs, hb⟩
      exact checkNode_complete (fun j hj => (hprior j hj).2) hf hs hb

private theorem checkStep_primrec : Primrec₂ checkStep := by
  unfold Primrec₂ checkStep checkNode
  let L {f : ℕ × List Bool → ℕ} (h : Primrec f) : Primrec (leftField ∘ f) :=
    Primrec.fst.comp (Primrec.unpair.comp h)
  let R {f : ℕ × List Bool → ℕ} (h : Primrec f) : Primrec (rightField ∘ f) :=
    Primrec.snd.comp (Primrec.unpair.comp h)
  let tag := L Primrec.fst
  let p := R Primrec.fst
  let eqCode {f : ℕ × List Bool → ℕ} (h : Primrec f) (c : ℕ) :
      Primrec fun a => f a == c := Primrec.beq.comp h (Primrec.const c)
  let parity {f : ℕ × List Bool → ℕ} (h : Primrec f) (b : ℕ) :
      Primrec fun a => f a % 2 == b :=
    eqCode (Primrec.nat_mod.comp h (Primrec.const 2)) b
  let lookup {f : ℕ × List Bool → ℕ} (h : Primrec f) :
      Primrec fun a => a.2[f a]?.getD false :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd h) (Primrec.const false)
  let isTag (c : ℕ) : PrimrecPred fun a : ℕ × List Bool => leftField a.1 = c :=
    Primrec.eq.comp tag (Primrec.const c)
  refine Primrec.ite (isTag 0) (parity p 0) ?_
  refine Primrec.ite (isTag 1) (eqCode p 0) ?_
  refine Primrec.ite (isTag 2) (Primrec.and.comp (parity (L p) 1) (parity (R (R p)) 1)) ?_
  refine Primrec.ite (isTag 3) ?_ ?_
  · let rel := L (R p)
    let args := R (R p)
    let guardAndName := R args
    exact Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp (eqCode (L p) 1)
            (Primrec.or.comp (eqCode rel 0) (eqCode rel 1)))
          (parity (L args) 1))
        (eqCode (L guardAndName) (codeFormula .top)))
      (parity (R guardAndName) 1)
  · refine Primrec.ite ((isTag 4).or ((isTag 6).or (isTag 7))) (lookup p) ?_
    exact Primrec.ite ((isTag 5).or ((isTag 8).or (isTag 9)))
      (Primrec.and.comp (lookup (L p)) (lookup (R p))) (Primrec.const false)

private theorem tabulate_primrec {α : Type*} [Primcodable α] {step : ℕ → List α → α}
    (hs : Primrec₂ step) : Primrec (tabulate step) := by
  have h : Primrec₂ fun i (entries : List α) => entries ++ [step i entries] :=
    (Primrec.list_append.comp Primrec.snd
      (Primrec.list_cons.comp (hs.comp Primrec.fst Primrec.snd) (Primrec.const []))).to₂
  refine (Primrec.nat_rec₁ [] h).of_eq ?_
  intro i
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg (fun entries => entries ++ [step i entries]) ih

/-- The syntactic restrictions of single-sided past LRV, including Boolean variable ownership,
can be checked on formula codes by a primitive recursive procedure. -/
private theorem valid_past_lrv_codes_computable : ComputablePred (fun n : ℕ => ∃ φ : GameFormula,
    codeFormula φ = n ∧ φ.InFragment pastFragment ∧ φ.SingleSided ∧
      environmentBooleansOnly φ) :=
  Cslib.Decidability.computablePred_of_primrec_bool
    (checkStep_primrec.comp Primrec.id (tabulate_primrec checkStep_primrec))
    checkTable_correct

section Translation

/-- Truth. -/
private def ctop : ℕ := Nat.pair 1 0

/-- The current `x` equals `y` from `r` rounds ago. -/
private def ctst (x r y : ℕ) : ℕ := Nat.pair 2 (Nat.pair x (Nat.pair r y))

/-- There is an earlier round. -/
private def csta : ℕ := Nat.pair 7 ctop

/-- The value of `y` differs from the one in the previous round. -/
private def cchg (y : ℕ) : ℕ := Nat.pair 5 (Nat.pair csta (Nat.pair 4 (ctst y 1 y)))

/-- The value of `y` changed strictly before the current round. -/
private def cevc (y : ℕ) : ℕ := Nat.pair 7 (Nat.pair 9 (Nat.pair ctop (cchg y)))

/-- The current `x` differs from some earlier `y`. -/
private def cdif (x y : ℕ) : ℕ := Nat.pair 5 (Nat.pair csta
  (Nat.pair 4 (Nat.pair 5 (Nat.pair (ctst x 1 y) (Nat.pair 4 (cevc y))))))

/-- Shift a code by `j` rounds. -/
private def cnxt (c j : ℕ) : ℕ := Nat.rec c (fun _ r => Nat.pair 6 r) j

/-- Translate one node, given the translations of the smaller codes. -/
private def trs (i : ℕ) (l : List ℕ) : ℕ :=
  if i.unpair.1 = 0 then Nat.pair 0 (i.unpair.2 / 2)
  else if i.unpair.1 = 1 then ctop
  else if i.unpair.1 = 2 then
    if i.unpair.2.unpair.2.unpair.1 % 2 = 0 then
      cnxt (ctst (i.unpair.2.unpair.2.unpair.2 / 2) (i.unpair.2.unpair.2.unpair.1 / 2)
        (i.unpair.2.unpair.1 / 2)) (i.unpair.2.unpair.2.unpair.1 / 2)
    else ctst (i.unpair.2.unpair.1 / 2) (i.unpair.2.unpair.2.unpair.1 / 2 + 1)
      (i.unpair.2.unpair.2.unpair.2 / 2)
  else if i.unpair.1 = 3 then
    if i.unpair.2.unpair.2.unpair.1 = 0 then
      Nat.pair 3 (Nat.pair (i.unpair.2.unpair.2.unpair.2.unpair.1 / 2)
        (i.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 / 2))
    else cdif (i.unpair.2.unpair.2.unpair.2.unpair.1 / 2)
      (i.unpair.2.unpair.2.unpair.2.unpair.2.unpair.2 / 2)
  else if i.unpair.1 = 4 ∨ i.unpair.1 = 6 ∨ i.unpair.1 = 7 then
    Nat.pair i.unpair.1 (l[i.unpair.2]?.getD 0)
  else Nat.pair i.unpair.1 (Nat.pair (l[i.unpair.2.unpair.1]?.getD 0)
    (l[i.unpair.2.unpair.2]?.getD 0))

/-- Translate a code. -/
private def tr (i : ℕ) : ℕ := trs i (tabulate trs i)

private theorem pcnxt {α : Type} [Primcodable α] {c j : α → ℕ} (hc : Primrec c) (hj : Primrec j) :
    Primrec fun x => cnxt (c x) (j x) :=
  Primrec.nat_rec' hj hc (ppair (Primrec.const 6) (psnd Primrec.snd)).to₂

private theorem ptrs : Primrec₂ trs := by
  have L : ∀ {f : ℕ × List ℕ → ℕ}, Primrec f → Primrec fun p => p.2[f p]?.getD 0 := fun h =>
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd h) (Primrec.const 0)
  have t : Primrec fun p : ℕ × List ℕ => p.1.unpair.1 := pfst (punp Primrec.fst)
  have q : Primrec fun p : ℕ × List ℕ => p.1.unpair.2 := psnd (punp Primrec.fst)
  have q1 := pfst (punp q)
  have q2 := psnd (punp q)
  have q21 := pfst (punp q2)
  have q22 := psnd (punp q2)
  have q221 := pfst (punp q22)
  have q222 := psnd (punp q22)
  have q2222 := psnd (punp q222)
  have c := fun k : ℕ => Primrec.const (α := ℕ × List ℕ) k
  have h := fun {f : ℕ × List ℕ → ℕ} (hf : Primrec f) => pdiv hf (c 2)
  have tst : ∀ {x r y : ℕ × List ℕ → ℕ}, Primrec x → Primrec r → Primrec y →
      Primrec fun p => ctst (x p) (r p) (y p) := fun hx hr hy =>
    ppair (c 2) (ppair hx (ppair hr hy))
  have chg : ∀ {y : ℕ × List ℕ → ℕ}, Primrec y → Primrec fun p => cchg (y p) := fun hy =>
    ppair (c 5) (ppair (c csta) (ppair (c 4) (tst hy (c 1) hy)))
  have evc : ∀ {y : ℕ × List ℕ → ℕ}, Primrec y → Primrec fun p => cevc (y p) := fun hy =>
    ppair (c 7) (ppair (c 9) (ppair (c ctop) (chg hy)))
  have dif : ∀ {x y : ℕ × List ℕ → ℕ}, Primrec x → Primrec y →
      Primrec fun p => cdif (x p) (y p) := fun hx hy =>
    ppair (c 5) (ppair (c csta) (ppair (c 4) (ppair (c 5) (ppair (tst hx (c 1) hy)
      (ppair (c 4) (evc hy))))))
  exact pite (qeq t (c 0)) (ppair (c 0) (h q)) (pite (qeq t (c 1)) (c ctop)
    (pite (qeq t (c 2)) (pite (qeq (pmod q21 (c 2)) (c 0))
      (pcnxt (tst (h q22) (h q21) (h q1)) (h q21))
      (tst (h q1) (padd (h q21) (c 1)) (h q22)))
    (pite (qeq t (c 3)) (pite (qeq q21 (c 0)) (ppair (c 3) (ppair (h q221) (h q2222)))
      (dif (h q221) (h q2222)))
    (pite (qor (qeq t (c 4)) (qor (qeq t (c 6)) (qeq t (c 7)))) (ppair t (L q))
      (ppair t (ppair (L q1) (L q2)))))))

private theorem ptr : Primrec tr := ptrs.comp Primrec.id (tabulate_primrec ptrs)

private theorem tr_child {i j : ℕ} (h : j < i) : (tabulate trs i)[j]?.getD 0 = tr j := by
  rw [tabulate_lookup trs h, Option.getD_some, tr]

variable {D : Type*} {a : ℕ → ℕ} {d : ℕ → ℕ → D} {i : ℕ}

private theorem sm0 (p : ℕ) : sm a d (Nat.pair 0 p) i ↔ dg 2 (a i) p = 1 := by
  rw [sm]; simp

private theorem sm1 (p : ℕ) : sm a d (Nat.pair 1 p) i := by
  rw [sm]; simp

private theorem sm2 (x r y : ℕ) : sm a d (ctst x r y) i ↔ r ≤ i ∧ d (i - r) y = d i x := by
  rw [ctst, sm]; simp

private theorem sm3 (x y : ℕ) : sm a d (Nat.pair 3 (Nat.pair x y)) i ↔ ∃ j < i, d j y = d i x := by
  rw [sm]; simp

private theorem sm4 (p : ℕ) : sm a d (Nat.pair 4 p) i ↔ ¬sm a d p i := by
  rw [sm]; simp

private theorem sm5 (p q : ℕ) : sm a d (Nat.pair 5 (Nat.pair p q)) i ↔ sm a d p i ∧ sm a d q i := by
  rw [sm]; simp

private theorem sm6 (p : ℕ) : sm a d (Nat.pair 6 p) i ↔ sm a d p (i + 1) := by
  rw [sm]; simp

private theorem sm7 (p : ℕ) : sm a d (Nat.pair 7 p) i ↔ ∃ j, j + 1 = i ∧ sm a d p j := by
  rw [sm]; simp

private theorem sm8 (p q : ℕ) : sm a d (Nat.pair 8 (Nat.pair p q)) i ↔
    ∃ j ≥ i, sm a d q j ∧ ∀ k, i ≤ k → k < j → sm a d p k := by
  rw [sm_unt (by simp)]; simp

private theorem sm9 (p q : ℕ) : sm a d (Nat.pair 9 (Nat.pair p q)) i ↔
    ∃ j ≤ i, sm a d q j ∧ ∀ k, j < k → k ≤ i → sm a d p k := by
  rw [sm_snc (by simp)]; simp

private theorem sm_cnxt (c j : ℕ) : ∀ i, sm a d (cnxt c j) i ↔ sm a d c (i + j) := by
  induction j with
  | zero => exact fun i => Iff.rfl
  | succ j ih =>
    intro i
    change sm a d (Nat.pair 6 (cnxt c j)) i ↔ _
    rw [sm6, ih, show i + 1 + j = i + (j + 1) by omega]

private theorem sm_csta : sm a d csta i ↔ 0 < i := by
  rw [csta, sm7]
  exact ⟨fun ⟨j, h, _⟩ => by omega, fun h => ⟨i - 1, by omega, sm1 _⟩⟩

private theorem sm_cchg (y : ℕ) : sm a d (cchg y) i ↔ 0 < i ∧ d (i - 1) y ≠ d i y := by
  rw [cchg, sm5, sm_csta, sm4, sm2]
  exact and_congr_right fun h => by simp [show 1 ≤ i from h]

private theorem sm_cdif (x y : ℕ) : sm a d (cdif x y) i ↔ ∃ j < i, d i x ≠ d j y := by
  rw [cdif, sm5, sm_csta, sm4, sm5, sm2, sm4, cevc, sm7]
  constructor
  · rintro ⟨h, h1⟩
    by_contra hcon
    push Not at hcon
    refine h1 ⟨⟨h, (hcon (i - 1) (by omega)).symm⟩, ?_⟩
    rintro ⟨j, hj, h2⟩
    obtain ⟨k, hk, h3, _⟩ := (sm9 _ _).mp h2
    obtain ⟨h4, h5⟩ := (sm_cchg y).mp h3
    exact h5 ((hcon (k - 1) (by omega)).symm.trans (hcon k (by omega)))
  · rintro ⟨j, hj, h⟩
    refine ⟨by omega, fun ⟨⟨_, h1⟩, h2⟩ => ?_⟩
    have h3 : ∀ k, j + k < i → d (j + k) y = d j y := by
      intro k
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro hk
        by_contra hcon
        refine h2 ⟨i - 1, by omega, (sm9 _ _).mpr ⟨j + (k + 1), by omega,
          (sm_cchg y).mpr ⟨by omega, fun h4 => hcon ?_⟩, fun _ _ _ => sm1 _⟩⟩
        rw [← ih (by omega), ← h4]
        rfl
    have h4 := h3 (i - 1 - j) (by omega)
    rw [show j + (i - 1 - j) = i - 1 by omega] at h4
    exact h (h1.symm.trans h4)

private theorem sm_letters {a' : ℕ → ℕ} (m : ℕ) (h :
  ∀ i, ∀ q ≤ m, dg 2 (a i) q = 1 ↔ dg 2 (a' i) q = 1) :
    ∀ i, sm a d m i ↔ sm a' d m i := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro i
  by_cases h0 : m.unpair.1 = 0
  · have e : m = Nat.pair 0 m.unpair.2 := by rw [← h0, Nat.pair_unpair]
    rw [e, sm0, sm0]
    exact h i _ (Nat.unpair_right_le m)
  have a0 := arg_lt h0
  have a1 := (Nat.unpair_left_le m.unpair.2).trans_lt a0
  have a2 := (Nat.unpair_right_le m.unpair.2).trans_lt a0
  have i0 := ih _ a0 fun i q hq => h i q (by omega)
  have i1 := ih _ a1 fun i q hq => h i q (by omega)
  have i2 := ih _ a2 fun i q hq => h i q (by omega)
  have e0 : sm a d m.unpair.2 = sm a' d m.unpair.2 := funext fun i => propext (i0 i)
  have e1 : sm a d m.unpair.2.unpair.1 = sm a' d m.unpair.2.unpair.1 :=
    funext fun i => propext (i1 i)
  have e2 : sm a d m.unpair.2.unpair.2 = sm a' d m.unpair.2.unpair.2 :=
    funext fun i => propext (i2 i)
  conv_lhs => rw [sm]
  conv_rhs => rw [sm]
  rw [dite_eq_right h0, dite_eq_right h0, e0, e1, e2]

end Translation

section Interface

private theorem tr0 (p : ℕ) : tr (Nat.pair 0 p) = Nat.pair 0 (p / 2) := by
  rw [tr, trs]; simp

private theorem tr1 (p : ℕ) : tr (Nat.pair 1 p) = ctop := by
  rw [tr, trs]; simp

private theorem tr2 (x j y : ℕ) : tr (Nat.pair 2 (Nat.pair x (Nat.pair j y))) =
    if j % 2 = 0 then cnxt (ctst (y / 2) (j / 2) (x / 2)) (j / 2)
    else ctst (x / 2) (j / 2 + 1) (y / 2) := by
  rw [tr, trs]; simp

private theorem tr3 (e c x g y : ℕ) :
  tr (Nat.pair 3 (Nat.pair e (Nat.pair c (Nat.pair x (Nat.pair g y))))) =
    if c = 0 then Nat.pair 3 (Nat.pair (x / 2) (y / 2)) else cdif (x / 2) (y / 2) := by
  rw [tr, trs]; simp

private theorem trU {g : ℕ} (hg : g = 4 ∨ g = 6 ∨ g = 7) (p : ℕ) :
    tr (Nat.pair g p) = Nat.pair g (tr p) := by
  have h := tr_child (child_lt (tag := g) (p := p) (by omega))
  rw [tr, trs]
  simp only [Nat.unpair_pair, h]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left hg]

private theorem trB {g : ℕ} (hg : g = 5 ∨ g = 8 ∨ g = 9) (p q : ℕ) :
    tr (Nat.pair g (Nat.pair p q)) = Nat.pair g (Nat.pair (tr p) (tr q)) := by
  have h0 := child_lt (tag := g) (p := Nat.pair p q) (by omega)
  have h1 := tr_child ((Nat.left_le_pair p q).trans_lt h0)
  have h2 := tr_child ((Nat.right_le_pair p q).trans_lt h0)
  rw [tr, trs]
  simp only [Nat.unpair_pair, h1, h2]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega),
    ite_eq_right (by omega)]

variable {D : Type*}

/-- The translation of the code of a formula has the same meaning as the formula. -/
private theorem tr_sat {a : ℕ → ℕ} {d : ℕ → ℕ → D}
    (v : Cslib.ωSequence (Valuation (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) D)) (N : ℕ)
    (ha : ∀ i, ∀ q ≤ N, dg 2 (a i) q = 1 ↔ (v i).bool (.inl q) = true)
    (hd : ∀ i x, d i x = (v i).data (.inr x)) (φ : GameFormula) :
    φ.InFragment pastFragment → φ.SingleSided → environmentBooleansOnly φ → codeFormula φ ≤ N →
      ∀ i, sm a d (tr (codeFormula φ)) i ↔ φ.Satisfies (.infinite v) i := by
  have hU : ∀ g p, 0 < g → Nat.pair g p ≤ N → p ≤ N := fun g p hg h => (child_lt hg).le.trans h
  induction φ with
  | atom q =>
    intro _ _ hb hN i
    cases q with
    | inr q => exact absurd hb (by simp [environmentBooleansOnly])
    | inl q =>
      rw [codeFormula, owner_left] at hN ⊢
      rw [tr0, sm0, Nat.mul_div_cancel_left _ (by omega), ha i q]
      · simp [Formula.Satisfies]
      · have := (Nat.right_le_pair 0 (2 * q)).trans hN
        omega
  | top =>
    intro _ _ _ _ i
    rw [codeFormula, tr1]
    exact iff_of_true (sm1 _) (Word.valid_infinite _ _)
  | offsetEq x j y =>
    intro _ hs _ _ i
    obtain ⟨hx, hy⟩ := hs
    cases x with
    | inl x => exact hx.elim
    | inr x =>
    cases y with
    | inl y => exact hy.elim
    | inr y =>
    have e : (Formula.offsetEq (.inr x) j (.inr y) : GameFormula).Satisfies (.infinite v) i ↔
        ∃ k : ℕ, (k : ℤ) = i + j ∧ d i x = d k y := by
      simp [Formula.Satisfies, hd]
    rw [e, codeFormula, owner_right, owner_right, tr2]
    have ex : (2 * x + 1) / 2 = x := by omega
    have ey : (2 * y + 1) / 2 = y := by omega
    rw [ex, ey]
    cases j with
    | ofNat k =>
      have ej : Equiv.intEquivNat (Int.ofNat k) = 2 * k := rfl
      rw [ej, ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by omega), sm_cnxt, sm2]
      constructor
      · rintro ⟨_, h⟩
        rw [Nat.add_sub_cancel] at h
        exact ⟨i + k, by simp, h⟩
      · rintro ⟨k', h1, h2⟩
        have : k' = i + k := by
          simp only [Int.ofNat_eq_natCast] at h1
          omega
        subst this
        exact ⟨by omega, by rw [Nat.add_sub_cancel]; exact h2⟩
    | negSucc k =>
      have ej : Equiv.intEquivNat (Int.negSucc k) = 2 * k + 1 := rfl
      rw [ej, ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega, sm2]
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨i - (k + 1), by omega, h'.symm⟩
      · rintro ⟨k', h1, h2⟩
        have : k' = i - (k + 1) := by omega
        subst this
        exact ⟨by omega, h2.symm⟩
  | obligation dr c x p y _ =>
    intro hf hs _ _ i
    have hdr : dr = .past := hf.2.2.2.1 rfl
    have hp : p = .top := hf.1 rfl
    subst hdr
    subst hp
    obtain ⟨hx, hy, _⟩ := hs
    cases x with
    | inl x => exact hx.elim
    | inr x =>
    cases y with
    | inl y => exact hy.elim
    | inr y =>
    have ex : (2 * x + 1) / 2 = x := by omega
    have ey : (2 * y + 1) / 2 = y := by omega
    rw [codeFormula, owner_right, owner_right, tr3, ex, ey]
    cases c with
    | equal =>
      rw [ite_eq_left (by simp), sm3]
      simp only [Formula.Satisfies, Word.lookup_infinite, Option.some.injEq, Direction.past_relates,
        Comparison.equal_relates, Word.valid_infinite, and_true]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, _, _, hj, rfl, rfl, by rw [← hd, ← hd, h]⟩
      · rintro ⟨j, _, _, hj, rfl, rfl, h⟩
        exact ⟨j, hj, by rw [hd, hd, h]⟩
    | different =>
      rw [ite_eq_right (by simp), sm_cdif]
      simp only [Formula.Satisfies, Word.lookup_infinite, Option.some.injEq, Direction.past_relates,
        Comparison.different_relates, Word.valid_infinite, and_true]
      constructor
      · rintro ⟨j, hj, h⟩
        exact ⟨j, _, _, hj, rfl, rfl, by rwa [← hd, ← hd]⟩
      · rintro ⟨j, _, _, hj, rfl, rfl, h⟩
        exact ⟨j, hj, by rwa [hd, hd]⟩
  | neg p ih =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    rw [trU (by omega), sm4, ih hf hs hb (hU _ _ (by omega) hN)]
    simp [Formula.Satisfies]
  | conj p q ihp ihq =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    have h := hU _ _ (by omega) hN
    rw [trB (by omega), sm5, ihp hf.1 hs.1 hb.1 ((Nat.left_le_pair _ _).trans h),
      ihq hf.2 hs.2 hb.2 ((Nat.right_le_pair _ _).trans h)]
    simp [Formula.Satisfies]
  | next p ih =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    rw [trU (by omega), sm6, ih hf hs hb (hU _ _ (by omega) hN)]
    simp [Formula.Satisfies]
  | prev p ih =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    rw [trU (by omega), sm7]
    simp only [ih hf hs hb (hU _ _ (by omega) hN), Formula.Satisfies, Word.valid_infinite, true_and]
  | «until» p q ihp ihq =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    have h := hU _ _ (by omega) hN
    rw [trB (by omega), sm8]
    simp only [ihp hf.1 hs.1 hb.1 ((Nat.left_le_pair _ _).trans h),
      ihq hf.2 hs.2 hb.2 ((Nat.right_le_pair _ _).trans h), Formula.Satisfies, Word.valid_infinite,
      true_and]
  | since p q ihp ihq =>
    intro hf hs hb hN i
    rw [codeFormula] at hN ⊢
    have h := hU _ _ (by omega) hN
    rw [trB (by omega), sm9]
    simp only [ihp hf.1 hs.1 hb.1 ((Nat.left_le_pair _ _).trans h),
      ihq hf.2 hs.2 hb.2 ((Nat.right_le_pair _ _).trans h), Formula.Satisfies, Word.valid_infinite,
      true_and]

private theorem hist_get (e : Game.EnvStrategy ℕ ℕ ℕ ℕ D) (s : Game.SysStrategy ℕ ℕ ℕ ℕ D) {n i : ℕ}
    (hi : i < n) : (Game.history e s n)[i]? = some (Game.play e s i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Game.history, List.getElem?_append]
    by_cases h : i < n
    · simpa [Game.history_length, h] using ih h
    · have hie : i = n := by omega
      subst hie
      simp [Game.history_length, Game.play]

/-- A certificate for the system gives a winning strategy. -/
private theorem win_of_sysC [Infinite D] {φ : GameFormula} (hf : φ.InFragment pastFragment)
    (hs : φ.SingleSided) (hb : environmentBooleansOnly φ) (h : SysC (tr (codeFormula φ))) :
    Game.HasWinningStrategy D φ := by
  obtain ⟨F, hF, hw⟩ := sysC_sound (D := D) h
  set m := tr (codeFormula φ) with hm
  let B : (ℕ → Bool) → ℕ := fun b => bs (m + 1) fun q => b q = true
  let lt : List (Valuation (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) D) → Valuation ℕ ℕ D → ℕ → ℕ := fun l e j =>
    match l[j]? with
    | some x => B fun q => x.bool (.inl q)
    | none => B e.bool
  let s : Game.SysStrategy ℕ ℕ ℕ ℕ D := fun l e => ⟨fun _ => false, F (lt l e) l.length⟩
  refine ⟨s, fun e => ?_⟩
  set v := Game.play e s with hv
  let a : ℕ → ℕ := fun j => B fun q => (v j).bool (.inl q)
  have hd : ∀ i x, F a i x = (v i).data (.inr x) := by
    intro i x
    rw [hv, Game.play_sys_data]
    change F a i x = F (lt (Game.history e s i) (e (Game.history e s i)))
      (Game.history e s i).length x
    rw [Game.history_length]
    refine congrFun (hF _ _ i fun j hj => ?_) x
    rcases eq_or_lt_of_le hj with rfl | hj
    · have h1 : (Game.history e s j)[j]? = none := by simp [Game.history_length]
      simp only [lt, h1]
      rfl
    · simp only [lt, hist_get e s hj]
      rfl
  have h1 := hw a fun i => bs_lt _ _
  let a' : ℕ → ℕ := fun j => bs (m + codeFormula φ + 1) fun q => (v j).bool (.inl q) = true
  rw [sm_letters (a' := a') m fun i q hq => (dg_bs (by omega)).trans (dg_bs (by omega)).symm] at h1
  exact (tr_sat v (codeFormula φ) (fun i q hq => dg_bs (by omega)) hd φ hf hs hb le_rfl 0).mp h1

/-- A certificate for the environment excludes winning strategies. -/
private theorem not_win_of_envC [Infinite D] {φ : GameFormula} (hf : φ.InFragment pastFragment)
    (hs : φ.SingleSided) (hb : environmentBooleansOnly φ) (h : EnvC (tr (codeFormula φ))) :
    ¬Game.HasWinningStrategy D φ := by
  rintro ⟨s, hw⟩
  obtain ⟨E, hE, hno⟩ := envC_sound (D := D) h
  obtain ⟨c0⟩ : Nonempty D := inferInstance
  let rows : List (Valuation (ℕ ⊕ ℕ) (ℕ ⊕ ℕ) D) → ℕ → ℕ → D := fun l j x =>
    match l[j]? with
    | some y => y.data (.inr x)
    | none => c0
  let e : Game.EnvStrategy ℕ ℕ ℕ ℕ D := fun l =>
    ⟨fun q => decide (dg 2 (E (rows l) l.length) q = 1), fun _ => c0⟩
  let v := Game.play e s
  let d : ℕ → ℕ → D := fun i x => (v i).data (.inr x)
  refine hno d ((tr_sat v (codeFormula φ) (fun i q _ => ?_) (fun _ _ => rfl) φ hf hs hb le_rfl
    0).mpr (hw e))
  have h1 : E (rows (Game.history e s i)) i = E d i := hE _ _ i fun j hj => funext fun x => by
    simp only [rows, hist_get e s hj]
    rfl
  change dg 2 (E d i) q = 1 ↔
    decide (dg 2 (E (rows (Game.history e s i)) (Game.history e s i).length) q = 1) = true
  rw [Game.history_length, h1, decide_eq_true_eq]

end Interface

/-- Winning-strategy existence for single-sided `LRV[⊤, ←]` games is decidable over any
infinite data domain. More precisely, the set of codes of formulas in this fragment
that mention only environment Boolean variables and system data variables and admit a
winning system strategy is computable. The ownership restrictions include the source's
condition that no system Boolean variable occurs (§5). Each formula has finite syntax over
countable variable names; ownership is included in its code. Invalid codes are rejected.

The imported LRV syntax and semantics extend `Cslib.LTL.Formula` and
`Cslib.LTL.Word.Satisfies` via `Formula.ofLTL` and `Formula.satisfies_ofLTL`.
In `Game.HasWinningStrategy`, the environment moves first, the system sees its current
valuation, and the resulting infinite word must satisfy the formula at zero (the source's
position one) against every environment strategy. The proof reduces to decidable
single-sided games on vector addition systems with states.

Source: D. Figueira, A. Majumdar and M. Praveen, "Playing with Repetitions in Data Words
Using Energy Games", Logical Methods in Computer Science 16(3):1 (2020),
doi:10.23638/LMCS-16(3:1)2020; arXiv:1802.07435v7, §§2–3 and 5. -/
public theorem single_sided_lrv_past_decidable (D : Type*) [Infinite D] :
    ComputablePred (fun n : ℕ => ∃ φ : GameFormula,
      codeFormula φ = n ∧ φ.InFragment pastFragment ∧ φ.SingleSided ∧
        environmentBooleansOnly φ ∧ Game.HasWinningStrategy D φ) := by
  obtain ⟨hV, hV'⟩ := ComputablePred.computable_iff_re_compl_re'.mp valid_past_lrv_codes_computable
  have hS : REPred fun n => SysC (tr n) := Partrec.comp re_sysC ptr.to_comp
  have hE : REPred fun n => EnvC (tr n) := Partrec.comp re_envC ptr.to_comp
  refine ComputablePred.computable_iff_re_compl_re'.mpr ⟨(rand hV hS).of_eq fun n => ?_,
    (ror hV' hE).of_eq fun n => ?_⟩
  · constructor
    · rintro ⟨⟨φ, rfl, hf, hs, hb⟩, h⟩
      exact ⟨φ, rfl, hf, hs, hb, win_of_sysC hf hs hb h⟩
    · rintro ⟨φ, rfl, hf, hs, hb, hw⟩
      exact ⟨⟨φ, rfl, hf, hs, hb⟩, (sysC_or_envC _).resolve_right fun h =>
        not_win_of_envC hf hs hb h hw⟩
  · constructor
    · rintro (h | h) ⟨φ, rfl, hf, hs, hb, hw⟩
      · exact h ⟨φ, rfl, hf, hs, hb⟩
      · exact not_win_of_envC hf hs hb h hw
    · intro h
      by_cases hv : ∃ φ : GameFormula, codeFormula φ = n ∧ φ.InFragment pastFragment ∧
          φ.SingleSided ∧ environmentBooleansOnly φ
      · obtain ⟨φ, rfl, hf, hs, hb⟩ := hv
        exact .inr ((sysC_or_envC _).resolve_left fun h' =>
          h ⟨φ, rfl, hf, hs, hb, win_of_sysC hf hs hb h'⟩)
      · exact .inl hv

end Cslib.Logic.RepeatingValuesWanted
