/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.DownUpOddGeneratingFunction
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Data.Fin.VecNotation
import Mathlib.RingTheory.MvPowerSeries.PiTopology
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Generating function for palindromic Arndt compositions

Fold the palindrome at its middle part. Its first half alternates, so an even-length
prefix is followed either by the middle part alone, or by a larger neighbor and the
middle part. Summing these choices gives the two contributions of lengths 1 and 3 mod 4.

Source: Nadji, Ahmia, Checa and Ramírez, Theorem 14, pp. 13–14,
<https://cs.uwaterloo.ca/journals/JIS/VOL28/Ramirez/ramirez19.pdf#page=13>.
-/

namespace MetaMathlibExt
@[expose] public section

/-- The middle index $\lfloor k/2 \rfloor$ of a tuple with $k > 0$ parts lies in `Fin k`, that is,
$\lfloor k/2 \rfloor < k$. -/
theorem palindromicArndtCount_middle_lt {k : ℕ} (h : 0 < k) : k / 2 < k :=
  Nat.div_lt_self h Nat.one_lt_two

/-- **Palindromic Arndt compositions.** An Arndt composition of $n$ with $k$ parts is a sequence
$(\sigma_1, \dots, \sigma_k)$ of positive integers with sum $n$ such that
$\sigma_{2i-1} > \sigma_{2i}$ whenever $2i \le k$; it is palindromic when
$\sigma_i = \sigma_{k+1-i}$ for all $i$. For $n, k, m \ge 0$, $p(n, k, m)$ is the number of
palindromic Arndt compositions of $n$ with $k \ge 1$ parts whose middle summand
$\sigma_{\lfloor k/2 \rfloor + 1}$ equals $m$; in particular $p(n, 0, m) = 0$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3 (the set `PA`). -/
def palindromicArndtCount (n k m : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter fun c =>
    (∀ i, 0 < c i) ∧
      (∀ i j : Fin k, (i : ℕ) % 2 = 0 → (j : ℕ) = i + 1 → c j < c i) ∧
      (∀ i j : Fin k, (i : ℕ) + j + 1 = k → c i = c j) ∧
      (if h : 0 < k then c ⟨k / 2, palindromicArndtCount_middle_lt h⟩ = m else False)).card

/-- **Palindromic Arndt generating function.** A palindromic Arndt composition of $n$ with
$k \ge 1$ parts is a tuple $(\sigma_1, \dots, \sigma_k)$ of positive integers with sum $n$ such
that $\sigma_{2i-1} > \sigma_{2i}$ whenever $2i \le k$, and $\sigma_i = \sigma_{k+1-i}$ for all
$i$; its middle summand is $\sigma_{\lfloor k/2 \rfloor + 1}$. The generating function
$PA(x, y, z)$ is the formal power series in $x, y, z$ with rational coefficients whose coefficient
of $x^n y^k z^m$ is the number of palindromic Arndt compositions of $n$ with $k$ parts and middle
summand $m$.

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Section 3.2 (definition of `PA`). -/
noncomputable def palindromicArndtGF : MvPowerSeries (Fin 3) ℚ := fun e =>
  (palindromicArndtCount (e 0) (e 1) (e 2) : ℚ)

namespace PalindromeFold

private abbrev entry (w : List ℕ) (i : ℕ) := w.getD i 0
private abbrev tip (w : List ℕ) := entry w (w.length - 1)
private abbrev center (w : List ℕ) := entry w (w.length / 2)
private def Pos (w : List ℕ) := ∀ i < w.length, 0 < entry w i
private def Zig (w : List ℕ) := Pos w ∧ ∀ i, i + 1 < w.length →
  (i % 2 = 0 → entry w (i + 1) < entry w i) ∧ (i % 2 = 1 → entry w i < entry w (i + 1))
private def Pal (w : List ℕ) := 0 < w.length ∧ Pos w ∧
  (∀ i, i + 1 < w.length → i % 2 = 0 → entry w (i + 1) < entry w i) ∧
  ∀ i j, i + j + 1 = w.length → entry w i = entry w j
private abbrev Prefix := {w : List ℕ // Zig w ∧ w.length % 2 = 0}
private abbrev PalWord := {w : List ℕ // Pal w}
private abbrev mirror (w : List ℕ) (m : ℕ) := w ++ [m] ++ w.reverse

private lemma append_left (w l : List ℕ) {i} (hi : i < w.length) :
    entry (w ++ l) i = entry w i := by
  simp only [entry, List.getD_eq_getElem _ _ hi,
    List.getD_eq_getElem _ _ (by simp; omega : i < (w ++ l).length),
    List.getElem_append_left hi]

private lemma append_end (w : List ℕ) (j : ℕ) : entry (w ++ [j]) w.length = j := by
  simp [entry, List.getElem_append_right]

private lemma tip_append (w : List ℕ) (j : ℕ) : tip (w ++ [j]) = j := by
  simp only [tip, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  exact append_end _ _

-- Appending a part changes only the final comparison; the empty prefix
-- has tip zero, so the same boundary condition enforces positivity.
private lemma zig_snoc (w : List ℕ) (m : ℕ) : Zig (w ++ [m]) ↔ Zig w ∧ 0 < m ∧
    (w.length % 2 = 0 → tip w < m) ∧ (w.length % 2 = 1 → m < tip w) := by
  have len : (w ++ [m]).length = w.length + 1 := by simp
  have emp (e : w.length = 0) : tip w = 0 := by simp [List.length_eq_zero_iff.mp e, tip, entry]
  have prev (h : 0 < w.length) : w.length - 1 + 1 = w.length := by omega
  constructor
  · rintro ⟨pos, alt⟩
    have pm : 0 < m := by simpa only [append_end] using pos w.length (by omega)
    have z : Zig w := by
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · rw [← append_left w [m] hi]; exact pos i (by omega)
      · simpa only [append_left w [m] hi, append_left w [m] (by omega : i < w.length)] using
          alt i (by omega)
    refine ⟨z, pm, ?_, ?_⟩
    · intro even; by_cases e : w.length = 0
      · rw [emp e]; exact pm
      have h := (alt (w.length - 1) (by omega)).2 (by omega)
      simpa only [prev (by omega), append_end,
        append_left w [m] (by omega : w.length - 1 < w.length)] using h
    · intro odd; have h := (alt (w.length - 1) (by omega)).1 (by omega)
      simpa only [prev (by omega), append_end,
        append_left w [m] (by omega : w.length - 1 < w.length)] using h
  · rintro ⟨⟨pos, alt⟩, pm, even, odd⟩; constructor
    · intro i hi; by_cases old : i < w.length
      · simpa only [append_left _ _ old] using pos i old
      · rw [show i = w.length by omega, append_end]; exact pm
    · intro i hi; by_cases old : i + 1 < w.length
      · simpa only [append_left _ _ old, append_left w [m] (by omega : i < w.length)] using
          alt i old
      · have endp : i + 1 = w.length := by omega
        rw [endp, append_end, append_left w [m] (by omega : i < w.length)]
        have e : entry w i = tip w := by unfold tip; congr 1; omega
        rw [e]; exact ⟨fun h => odd (by omega), fun h => even (by omega)⟩

private lemma mirror_entry (w : List ℕ) (m i : ℕ) (hi : i < 2 * w.length + 1) :
    entry (mirror w m) i =
      if i ≤ w.length then entry (w ++ [m]) i else entry w (2 * w.length - i) := by
  have len : (w ++ [m]).length = w.length + 1 := by simp
  by_cases left : i ≤ w.length
  · simpa [left] using append_left (w ++ [m]) w.reverse (by omega : i < (w ++ [m]).length)
  · simp only [left, ite_false]; unfold mirror entry
    have lt : i < (w ++ [m]++w.reverse).length := by simp; omega
    rw [List.getD_eq_getElem _ _ lt, List.getElem_append_right (by omega), List.getElem_reverse,
      List.getD_eq_getElem _ _ (by omega : 2 * w.length - i < w.length)]
    congr 1; omega

private lemma mirror_sym (w : List ℕ) (m i j : ℕ) (h : i + j = 2 * w.length) :
    entry (mirror w m) i = entry (mirror w m) j := by
  rw [mirror_entry _ _ _ (by omega), mirror_entry _ _ _ (by omega)]
  split_ifs <;> rename_i hi hj
  · congr 1; omega
  · rw [append_left w [m] (by omega)]; congr 1; omega
  · rw [append_left w [m] (by omega)]; congr 1; omega
  · omega

-- In an odd palindrome, the reflected descent conditions supply the upward
-- comparisons omitted by the definition of an Arndt composition.
private lemma mirror_ok (w : List ℕ) (m : ℕ) : Pal (mirror w m) ↔ Zig (w ++ [m]) := by
  have len : (mirror w m).length = 2 * w.length + 1 := by simp [mirror]; omega
  have half : (w ++ [m]).length = w.length + 1 := by simp
  have first (i) (h : i ≤ w.length) : entry (mirror w m) i = entry (w ++ [m]) i :=
    (mirror_entry w m i (by omega)).trans (ite_eq_left h)
  constructor
  · rintro ⟨_, pos, desc, sym⟩
    refine ⟨fun i hi => (first i (by omega)) ▸ pos i (by omega), ?_⟩
    intro i hi; rw [← first i (by omega), ← first (i + 1) (by omega)]
    refine ⟨desc i (by omega), ?_⟩; intro odd
    let j := 2 * w.length - (i + 1)
    rw [mirror_sym w m i (j + 1) (by dsimp [j]; omega),
      mirror_sym w m (i + 1) j (by dsimp [j]; omega)]
    apply desc j <;> dsimp [j] <;> omega
  · rintro ⟨pos, alt⟩; refine ⟨by omega, ?_, ?_, fun i j h => mirror_sym _ _ _ _ (by omega)⟩
    · intro i hi; by_cases a : i ≤ w.length
      · rw [first _ a]; exact pos _ (by omega)
      · rw [mirror_sym w m i (2 * w.length - i) (by omega), first _ (by omega)]
        exact pos _ (by omega)
    · intro i hi even; by_cases a : i + 1 ≤ w.length
      · rw [first _ a, first _ (by omega)]; exact (alt i (by omega)).1 even
      · let j := 2 * w.length - (i + 1)
        rw [mirror_sym w m (i + 1) j (by dsimp [j]; omega),
          mirror_sym w m i (j + 1) (by dsimp [j]; omega),
          first j (by dsimp [j]; omega), first (j + 1) (by dsimp [j]; omega)]
        exact (alt j (by dsimp [j]; omega)).2 (by dsimp [j]; omega)

private lemma pal_half {w : List ℕ} (good : Pal w) :
    let h := w.length / 2
    w.length = 2 * h + 1 ∧ w = mirror (w.take h) (center w) := by
  intro h
  obtain ⟨pos, _, desc, sym⟩ := good
  have odd : w.length % 2 = 1 := by
    by_contra! no
    have a := desc 0 (by omega) (by decide)
    have b := desc (w.length - 2) (by omega) (by omega)
    rw [sym 0 (w.length - 1) (by omega), sym 1 (w.length - 2) (by omega)] at a
    rw [show w.length - 2 + 1 = w.length - 1 by omega] at b; exact a.not_gt b
  have len : w.length = 2 * h + 1 := by dsimp [h]; omega
  have hl : (w.take h).length = h := by simp; omega
  refine ⟨len, List.ext_getElem (by simp [mirror, hl]; omega) ?_⟩
  intro i hi hj
  rw [← List.getD_eq_getElem _ 0 hi, ← List.getD_eq_getElem _ 0 hj]
  change entry w i = entry (mirror (w.take h) (center w)) i
  rw [mirror_entry _ _ _ (by omega)]; by_cases lt : i < h
  · rw [ite_eq_left (by omega), append_left _ _ (by omega)]; unfold entry
    rw [List.getD_eq_getElem _ _ (by omega : i < (w.take h).length),
      List.getElem_take, List.getD_eq_getElem _ _ hi]
  · by_cases eq : i = h
    · subst i; rw [ite_eq_left (by omega)]
      simpa only [hl] using (append_end (w.take h) (center w)).symm
    · rw [ite_eq_right (by omega), hl, sym i (2 * h - i) (by omega)]
      unfold entry; rw [List.getD_eq_getElem _ _ (by omega : 2 * h - i < (w.take h).length),
        List.getElem_take, List.getD_eq_getElem _ _ (by omega : 2 * h - i < w.length)]

-- For a prefix with tip j, the middle is j+1+b, or else the next peak is
-- j+1+a and the middle ranges from one to j+a.
private abbrev Extra (j : ℕ) := ℕ ⊕ (Σ d : ℕ, Fin (j + d))
private abbrev Data := Σ w : Prefix, Extra (tip w.val)
private def build (d : Data) : List ℕ := match d with
  | ⟨w, .inl b⟩ => mirror w.val (tip w.val + 1 + b)
  | ⟨w, .inr ⟨a, b⟩⟩ => mirror (w.val ++ [tip w.val + 1 + a]) (b.val + 1)

private lemma build_good (d : Data) : Pal (build d) := by
  rcases d with ⟨⟨w, z, even⟩, b | ⟨a, b⟩⟩
  · apply (mirror_ok ..).mpr; rw [zig_snoc]; dsimp only []
    exact ⟨z, by omega, fun _ => by omega, by omega⟩
  · apply (mirror_ok ..).mpr; rw [zig_snoc, zig_snoc]
    have lt := b.isLt; change b.val < tip w + a at lt
    dsimp only []
    simp only [List.length_append, List.length_singleton, tip_append]
    exact ⟨⟨z, by omega, fun _ => by omega, by omega⟩, by omega, by omega, fun _ => by omega⟩


private lemma mirror_parts (w : List ℕ) (m : ℕ) :
    (mirror w m).take ((mirror w m).length / 2) = w ∧ center (mirror w m) = m := by
  have len : (mirror w m).length / 2 = w.length := by simp [mirror]; omega
  constructor
  · rw [len]; simp [mirror, List.append_assoc]
  · unfold center; rw [len]; rw [mirror_entry _ _ _ (by omega), ite_eq_left le_rfl, append_end]

private lemma mirror_inj {u v : List ℕ} {a b : ℕ} (e : mirror u a = mirror v b) :
    u = v ∧ a = b := by
  exact ⟨(mirror_parts u a).1.symm.trans
    ((congrArg (fun l : List ℕ => l.take (l.length / 2)) e).trans (mirror_parts v b).1),
    (mirror_parts u a).2.symm.trans ((congrArg center e).trans (mirror_parts v b).2)⟩

private def buildPal (d : Data) : PalWord := ⟨build d, build_good d⟩

private theorem build_inj : Function.Injective buildPal := by
  rintro ⟨⟨u, zu, eu⟩, d⟩ ⟨⟨v, zv, ev⟩, e⟩ same
  have eq := congrArg Subtype.val same
  rcases d with b | ⟨h, b⟩ <;> rcases e with c | ⟨k, c⟩ <;> change mirror _ _ = mirror _ _ at eq <;>
    obtain ⟨lr, ct⟩ := mirror_inj eq
  · change u = v at lr; subst v; congr; dsimp at ct; omega
  · change u = v ++ [_] at lr; have := congrArg List.length lr; simp at this; omega
  · change u++[_] = v at lr; have := congrArg List.length lr; simp at this; omega
  · have parts := List.append_inj lr (by have := congrArg List.length lr; simp at this; omega)
    have uv : u = v := parts.1; subst v
    have hk : h = k := by have := congrArg tip lr; simp only [tip_append] at this; omega
    subst k; have bc : b = c := Fin.ext (by dsimp at ct; omega); subst c; rfl

private theorem build_surj : Function.Surjective buildPal := by
  rintro ⟨w, pal⟩
  let h := w.take (w.length / 2); let m := center w
  have wh : w = mirror h m := (pal_half pal).2
  have ok := (mirror_ok h m).mp (wh ▸ pal); obtain ⟨zh, pm, peak, valley⟩ := (zig_snoc ..).mp ok
  by_cases even : h.length % 2 = 0
  · let p : Prefix := ⟨h, zh, even⟩
    refine ⟨⟨p, .inl (m - tip h - 1)⟩, Subtype.ext ?_⟩
    change mirror h (tip h + 1 + (m - tip h - 1)) = w
    rw [← show m = tip h + 1 + (m - tip h - 1) by have := peak even; omega, ← wh]
  · have hn : h ≠ [] := by intro emp; simp [emp] at even
    let v := h.dropLast; let t := h.getLast hn
    have ht : v ++ [t] = h := List.dropLast_append_getLast hn
    have z := (zig_snoc v t).mp (ht.symm ▸ zh)
    have len := congrArg List.length ht
    simp only [List.length_append, List.length_singleton] at len
    have ev : v.length % 2 = 0 := by omega
    have bigger := z.2.2.1 ev
    have last : tip h = t := ht ▸ tip_append v t
    have mt := valley (by omega); rw [last] at mt
    let p : Prefix := ⟨v, z.1, ev⟩
    let d := t - tip v - 1
    have rise : tip v + 1 + d = t := by dsimp [d]; omega
    let b : Fin (tip v + d) := ⟨m - 1, by omega⟩
    refine ⟨⟨p, .inr ⟨d, b⟩⟩, Subtype.ext ?_⟩
    change mirror (v ++ [tip v + 1 + d]) (m - 1 + 1) = w
    rw [rise, ht, show m - 1 + 1 = m by omega, ← wh]

private noncomputable def buildEquiv : Data ≃ PalWord :=
  Equiv.ofBijective buildPal ⟨build_inj, build_surj⟩


open MvPowerSeries Finset
open scoped MvPowerSeries.WithPiTopology

-- Use coefficientwise convergence with the discrete topology on coefficients,
-- so every admissible formal substitution acts continuously.
private abbrev discreteRatUniform : UniformSpace ℚ := ⊥
private abbrev discreteRatTopology : TopologicalSpace ℚ := (⊥ : UniformSpace ℚ).toTopologicalSpace
attribute [local instance] discreteRatUniform discreteRatTopology

private abbrev R := MvPowerSeries (Fin 3) ℚ
private abbrev Deg := Fin 3 →₀ ℕ
private noncomputable abbrev x : R := X 0
private noncomputable abbrev y : R := X 1
private noncomputable abbrev z : R := X 2
private noncomputable def deg (a b c : ℕ) : Deg :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
private lemma deg_eq {a b c} {e : Deg} : deg a b c = e ↔ a = e 0 ∧ b = e 1 ∧ c = e 2 := by
  constructor
  · intro h; exact ⟨by simpa [deg] using DFunLike.congr_fun h 0,
      by simpa [deg] using DFunLike.congr_fun h 1,
      by simpa [deg] using DFunLike.congr_fun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩; ext i; fin_cases i <;> simp [deg]

private noncomputable abbrev mon (a b c : ℕ) : R := x ^ a * y ^ b * z ^ c
private lemma mon_eq (a b c) : mon a b c = monomial (deg a b c) (1:ℚ) := by
  simp only [mon, x, y, z, X_pow_eq, monomial_mul_monomial, one_mul, deg]

private noncomputable def bag (P : List ℕ → Prop) (tag : List ℕ → ℕ) (n k j : ℕ) :=
  @Finset.filter _ (fun f : Fin k → ℕ => P (List.ofFn f) ∧ tag (List.ofFn f) = j)
    (fun _ => Classical.propDecidable _) (Finset.Nat.antidiagonalTuple k n)

private lemma bag_mem {P tag n k j} {f : Fin k → ℕ} : f ∈ bag P tag n k j ↔
    (List.ofFn f).sum = n ∧ P (List.ofFn f) ∧ tag (List.ofFn f) = j := by
  simp only [bag, mem_filter, Finset.Nat.mem_antidiagonalTuple, List.sum_ofFn]

-- Summing one monomial for each word recovers the finite tuple count in every
-- tridegree, including the empty word when the predicate permits it.
private lemma sum_words (P : List ℕ → Prop) (tag : List ℕ → ℕ) :
    HasSum (fun w : {w // P w} => mon w.val.sum w.val.length (tag w.val))
      (fun e => ((bag P tag (e 0) (e 1) (e 2)).card : ℚ) : R) := by
  classical
  refine MvPowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff.mpr fun e => ?_
  let W := {w : {u // P u} | deg w.val.sum w.val.length (tag w.val) = e}
  let B := bag P tag (e 0) (e 1) (e 2)
  let f (v : B) : W := ⟨⟨List.ofFn v.val, (bag_mem.mp v.prop).2.1⟩,
    deg_eq.mpr ⟨(bag_mem.mp v.prop).1, List.length_ofFn, (bag_mem.mp v.prop).2.2⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro i j eqn; apply Subtype.ext
      exact List.ofFn_injective (congrArg (fun u : W => u.val.val) eqn)
    · rintro ⟨⟨w, hp⟩, he⟩; obtain ⟨sm, len, t⟩ := deg_eq.mp he
      let v (i : Fin (e 1)) := entry w i.val
      have vw : List.ofFn v = w := by
        apply List.ext_getElem (by simpa using len.symm); intro i hi hj
        simp only [List.getElem_ofFn, v, entry, List.getD_eq_getElem _ _ hj]
      exact ⟨⟨v, bag_mem.mpr (vw ▸ ⟨sm, hp, t⟩)⟩, Subtype.ext (Subtype.ext vw)⟩
  have support : HasSum (fun _ : W => (1:ℚ)) (B.card:ℚ) := by
    apply ((Equiv.ofBijective f bij).hasSum_iff).mp
    change HasSum (fun _ : B => (1:ℚ)) (B.card:ℚ)
    simpa using (hasSum_fintype (fun _ : B => (1:ℚ)))
  apply ((hasSum_subtype_iff_indicator (s := W) (f := fun _ => (1:ℚ))).mp support).congr_fun
  intro w; simp [W, mon_eq, coeff_monomial, Set.indicator_apply, eq_comm]

private lemma ofFn_entry {k} (f : Fin k → ℕ) (i) (h : i < k) :
    entry (List.ofFn f) i = f ⟨i, h⟩ := by
  simp only [entry,
    List.getD_eq_getElem (List.ofFn f) 0 (by simpa using h : i < (List.ofFn f).length),
    List.getElem_ofFn]

private lemma zig_tuple {k} (f : Fin k → ℕ) : Zig (List.ofFn f) ↔
    (∀ i, 0 < f i) ∧ ∀ i j : Fin k, j.val = i.val + 1 →
      (i.val % 2 = 0 → f j < f i) ∧ (i.val % 2 = 1 → f i < f j) := by
  simp only [Zig, Pos, List.length_ofFn]; constructor
  · rintro ⟨pos, alt⟩; refine ⟨fun i => ?_, fun i j e => ?_⟩
    · simpa only [ofFn_entry _ _ i.isLt] using pos i.val i.isLt
    · have lt := j.isLt; rw [e] at lt; have h := alt i.val lt
      rw [ofFn_entry _ _ i.isLt, ofFn_entry _ _ lt] at h; simpa only [← e, Fin.eta] using h
  · rintro ⟨pos, alt⟩; refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [ofFn_entry _ _ hi]; exact pos _
    · have lt : i < k := by omega
      rw [ofFn_entry _ _ hi, ofFn_entry _ _ lt]; exact alt ⟨i, lt⟩ ⟨_, hi⟩ rfl

private lemma pal_tuple {k} (f : Fin k → ℕ) : Pal (List.ofFn f) ↔
    0 < k ∧ (∀ i, 0 < f i) ∧ (∀ i j : Fin k, i.val % 2 = 0 → j.val = i.val + 1 → f j < f i) ∧
      ∀ i j : Fin k, i.val + j.val + 1 = k → f i = f j := by
  simp only [Pal, Pos, List.length_ofFn]; constructor
  · rintro ⟨kpos, pos, alt, sym⟩
    refine ⟨kpos, fun i => ?_, fun i j even eqn => ?_, fun i j eqn => ?_⟩
    · simpa only [ofFn_entry _ _ i.isLt] using pos i.val i.isLt
    · have lt := j.isLt; rw [eqn] at lt; have h := alt i.val lt even
      rw [ofFn_entry _ _ i.isLt, ofFn_entry _ _ lt] at h; simpa only [← eqn, Fin.eta] using h
    · simpa only [ofFn_entry _ _ i.isLt, ofFn_entry _ _ j.isLt] using sym i.val j.val eqn
  · rintro ⟨kpos, pos, alt, sym⟩
    refine ⟨kpos, fun i hi => ?_, fun i hi ep => ?_, fun i j eqn => ?_⟩
    · rw [ofFn_entry _ _ hi]; exact pos _
    · have lt : i < k := by omega
      rw [ofFn_entry _ _ hi, ofFn_entry _ _ lt]; exact alt ⟨i, lt⟩ ⟨_, hi⟩ ep rfl
    · have il : i < k := by omega
      have jl : j < k := by omega
      rw [ofFn_entry _ _ il, ofFn_entry _ _ jl]; exact sym ⟨_, il⟩ ⟨_, jl⟩ eqn

private lemma pal_bag (n k j) : (bag Pal center n k j).card = palindromicArndtCount n k j := by
  classical
  apply congrArg card; ext f; simp only [bag, mem_filter, pal_tuple]
  by_cases h : 0 < k
  · have ce : center (List.ofFn f) = f ⟨k / 2, by omega⟩ := by
      simp only [center, List.length_ofFn, ofFn_entry _ _ (by omega : k / 2 < k)]
    simp only [ce, h, true_and]; tauto
  · simp [h]

private lemma prefix_bag (n k j) : (bag (fun w => Zig w ∧ w.length % 2 = 0) tip n k j).card =
    if k % 2 = 0 then downUpCompositionCount n k j else 0 := by
  classical
  by_cases even : k % 2 = 0
  · rw [ite_eq_left even]; apply congrArg card; ext f
    simp only [bag, mem_filter, zig_tuple, List.length_ofFn, even, and_true]
    by_cases h : 0 < k
    · have last : tip (List.ofFn f) = f ⟨k - 1, by omega⟩ := by
        simp only [tip, List.length_ofFn, ofFn_entry _ _ (by omega : k - 1 < k)]
      simp only [last, dite_eq_left h]; tauto
    · have eqn : k = 0 := by omega
      subst k; simp [tip, entry]
  · rw [ite_eq_right even, card_eq_zero]; apply eq_empty_iff_forall_notMem.mpr; intro f hf
    exact even (by simpa only [List.length_ofFn] using (bag_mem.mp hf).2.1.2)

private lemma pal_sum :
    HasSum (fun w : PalWord => mon w.val.sum w.val.length (center w.val)) palindromicArndtGF := by
  unfold palindromicArndtGF
  simpa only [pal_bag] using sum_words Pal center

private lemma prefix_sum :
    HasSum (fun w : Prefix => mon w.val.sum w.val.length (tip w.val)) downUpEvenGF := by
  unfold downUpEvenGF
  simpa only [prefix_bag, Nat.cast_ite, Nat.cast_zero] using
    sum_words (fun w => Zig w ∧ w.length % 2 = 0) tip


private noncomputable abbrev A : R := x * z
private noncomputable abbrev B : R := x ^ 2
private noncomputable abbrev D : R := x ^ 3 * z
private noncomputable abbrev scale (w : Prefix) : R := B ^ w.val.sum * (y ^ 2) ^ w.val.length
private noncomputable abbrev wt (d : Data) : R :=
  mon (build d).sum (build d).length (center (build d))
private noncomputable abbrev shift1 : R := x * y * z
private noncomputable abbrev shift3 : R := x ^ 3 * y ^ 3 * z

private lemma term1 (w : Prefix) (b : ℕ) : wt ⟨w, .inl b⟩ =
    shift1 * scale w * A ^ (tip w.val) * A ^ b := by
  simp only [wt, build, (mirror_parts ..).2, mon, mirror, List.sum_append, List.sum_reverse,
    List.sum_cons, List.sum_nil, List.length_append, List.length_singleton,
    List.length_reverse, add_zero]
  unfold shift1 scale A B
  simp only [pow_add, pow_one, mul_pow]; ring

private lemma term3 (w : Prefix) (a : ℕ) (b : Fin (tip w.val + a)) : wt ⟨w, .inr ⟨a, b⟩⟩ =
    shift3 * scale w * B ^ (tip w.val) * B ^ a * A ^ b.val := by
  simp only [wt, build, (mirror_parts ..).2, mon, mirror, List.sum_append, List.sum_reverse,
    List.sum_cons, List.sum_nil, List.length_append, List.length_singleton,
    List.length_reverse, add_zero]
  unfold shift3 scale A B
  simp only [pow_add, pow_one, mul_pow]; ring

private lemma geo {q : R} (h : constantCoeff q = 0) : HasSum (fun i : ℕ => q ^ i) (1 - q)⁻¹ := by
  have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero h
  rw [(MvPowerSeries.inv_eq_iff_mul_eq_one (by simp [h] : constantCoeff (1 - q) ≠ 0)).mpr
    hs.tsum_pow_mul_one_sub]
  exact hs.hasSum

private lemma cm (q : R) (hq : constantCoeff q = 0) : HasSubst (![B, y ^ 2, q] : Fin 3 → R) := by
  rw [hasSubst_def]; refine ⟨?_, fun _ => Set.toFinite _⟩
  intro i; fin_cases i <;> simp [B, x, y, hq]

private lemma sub_sum (q : R) (hq : constantCoeff q = 0) :
    HasSum (fun w : Prefix => scale w * q ^ (tip w.val)) (subst ![B, y ^ 2, q] downUpEvenGF) := by
  let f := substAlgHom (R := ℚ) (cm q hq)
  have cont : Continuous f := by
    rw [show (f : R → R) = subst ![B, y ^ 2, q] from coe_substAlgHom _]
    exact continuous_subst (cm q hq)
  rw [← substAlgHom_apply (cm q hq) downUpEvenGF]
  apply (prefix_sum.map f cont).congr_fun
  intro w; simp only [Function.comp_apply, mon, scale, f, map_mul, map_pow, x, y, z, substAlgHom_X]
  rfl

private noncomputable abbrev inner (w : Prefix) : R :=
  shift1 * scale w * A ^ (tip w.val) * (1 - A)⁻¹ +
  shift3 * scale w * B ^ (tip w.val) * (1 - A)⁻¹ * (1 - B)⁻¹ -
  shift3 * scale w * D ^ (tip w.val) * (1 - A)⁻¹ * (1 - D)⁻¹

private lemma finite_geom (r : ℕ) : (∑ i : Fin r, A ^ i.val) = (1 - A ^ r) * (1 - A)⁻¹ := by
  have g := geom_sum_mul_neg A r
  rw [Fin.sum_univ_eq_sum_range]
  rw [← g, mul_assoc, MvPowerSeries.mul_inv_cancel _ (by simp [A, x, z]), mul_one]

-- Summing the finitely many legal middle values subtracts the forbidden tail.
-- The remaining sums over the neighbor height have ratios x² and x³z.
private lemma row_total (w : Prefix) (a : ℕ) :
    (∑ b : Fin (tip w.val + a), wt ⟨w, .inr ⟨a, b⟩⟩) =
      shift3 * scale w * B ^ (tip w.val) * (1 - A)⁻¹ * B ^ a -
      shift3 * scale w * D ^ (tip w.val) * (1 - A)⁻¹ * D ^ a := by
  simp only [term3, ← Finset.mul_sum, finite_geom, pow_add]
  have rel : D = B * A := by unfold D B A; ring
  rw [rel, mul_pow, mul_pow]; ring

private lemma wide_sum (w : Prefix)
    (sum : Summable (fun t : Σ a : ℕ, Fin (tip w.val + a) => wt ⟨w, .inr t⟩)) :
    HasSum (fun t : Σ a : ℕ, Fin (tip w.val + a) => wt ⟨w, .inr t⟩)
      (shift3 * scale w * B ^ (tip w.val) * (1 - A)⁻¹ * (1 - B)⁻¹ -
       shift3 * scale w * D ^ (tip w.val) * (1 - A)⁻¹ * (1 - D)⁻¹) := by
  have c2 := (geo (q := B) (by simp [B, x])).mul_left
    (shift3 * scale w * B ^ (tip w.val) * (1 - A)⁻¹)
  have c3 := (geo (q := D) (by simp [D, x, z])).mul_left
    (shift3 * scale w * D ^ (tip w.val) * (1 - A)⁻¹)
  refine (c2.sub c3).sigma_of_hasSum (fun a => ?_) sum
  rw [← row_total]; exact hasSum_fintype _

private lemma sum_inside (w : Prefix)
    (summable : Summable (fun e : Extra (tip w.val) => wt ⟨w, e⟩)) :
    HasSum (fun e : Extra (tip w.val) => wt ⟨w, e⟩) (inner w) := by
  have c1 := (geo (q := A) (by simp [A, x, z])).mul_left (shift1 * scale w * A ^ (tip w.val))
  have small : HasSum (fun i : ℕ => wt ⟨w, .inl i⟩)
      (shift1 * scale w * A ^ (tip w.val) * (1 - A)⁻¹) :=
    c1.congr_fun (term1 w)
  have big := wide_sum w (summable.comp_injective Sum.inr_injective)
  unfold inner; rw [add_sub_assoc]
  exact HasSum.sum (f := fun e : Extra (tip w.val) => wt ⟨w, e⟩) small big

private lemma main_identity : palindromicArndtGF =
    shift1 * (1 - A)⁻¹ * subst ![B, y ^ 2, A] downUpEvenGF +
    shift3 * ((1 - B) * (1 - A))⁻¹ * subst ![B, y ^ 2, B] downUpEvenGF -
    shift3 * ((1 - A) * (1 - D))⁻¹ * subst ![B, y ^ 2, D] downUpEvenGF := by
  have hp : HasSum wt palindromicArndtGF := buildEquiv.hasSum_iff.mpr pal_sum
  have outer := hp.sigma (fun w => sum_inside w (hp.summable.sigma_factor w))
  have s1 := (sub_sum A (by simp [A, x, z])).mul_left (shift1 * (1 - A)⁻¹)
  have s2 := (sub_sum B (by simp [B, x])).mul_left (shift3 * ((1 - B) * (1 - A))⁻¹)
  have s3 := (sub_sum D (by simp [D, x, z])).mul_left (shift3 * ((1 - A) * (1 - D))⁻¹)
  have mulInv (a b : R) (ha : constantCoeff a = 0) (hb : constantCoeff b = 0) :
      ((1 - a) * (1 - b))⁻¹ = (1 - a)⁻¹ * (1 - b)⁻¹ := by
    apply (MvPowerSeries.inv_eq_iff_mul_eq_one (by simp [ha, hb])).mpr
    calc _ = ((1 - a)⁻¹ * (1 - a)) * ((1 - b)⁻¹ * (1 - b)) := by ring
         _ = 1 := by
           rw [MvPowerSeries.inv_mul_cancel _ (by simp [ha]),
             MvPowerSeries.inv_mul_cancel _ (by simp [hb]), one_mul]
  apply outer.unique
  apply ((s1.add s2).sub s3).congr_fun
  intro w; unfold inner
  rw [mulInv B A (by simp [B, x]) (by simp [A, x, z]),
    mulInv A D (by simp [A, x, z]) (by simp [D, x, z])]; ring

end PalindromeFold

/-- **Generating function of palindromic Arndt compositions.** Let $PA(x, y, z)$ be the
generating function of nonempty palindromic Arndt compositions by weight ($x$), number of parts
($y$) and middle summand ($z$), and let $F(x, y, z)$ be the generating function of down/up
compositions $\sigma_1 > \sigma_2 < \sigma_3 > \cdots$ with an even number of parts by weight
($x$), number of parts ($y$) and last part ($z$). Then, as formal power series over $\mathbb{Q}$,
$$
PA(x, y, z) = \frac{xyz}{1 - xz} F(x^2, y^2, xz) +
\frac{x^3 y^3 z}{(1 - x^2)(1 - xz)} F(x^2, y^2, x^2) -
\frac{x^3 y^3 z}{(1 - xz)(1 - x^3 z)} F(x^2, y^2, x^3 z).
$$

Source: Mohammed L. Nadji, Moussa Ahmia, Daniel F. Checa, and José L. Ramírez, *Arndt
Compositions with Restricted Parts, Palindromes, and Colored Variants*, Journal of Integer
Sequences 28 (2025), Article 25.3.6, Theorem 14 (`jis-2025-25.3.6-thm-14`). -/
public theorem palindromicArndtGF_eq :
    palindromicArndtGF =
      MvPowerSeries.X 0 * MvPowerSeries.X 1 * MvPowerSeries.X 2 *
          (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2)⁻¹ *
          MvPowerSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2,
            MvPowerSeries.X 0 * MvPowerSeries.X 2] downUpEvenGF +
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 *
          ((1 - MvPowerSeries.X 0 ^ 2) * (1 - MvPowerSeries.X 0 * MvPowerSeries.X 2))⁻¹ *
          MvPowerSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2,
            MvPowerSeries.X 0 ^ 2] downUpEvenGF -
        MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 1 ^ 3 * MvPowerSeries.X 2 *
          ((1 - MvPowerSeries.X 0 * MvPowerSeries.X 2) *
            (1 - MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 2))⁻¹ *
          MvPowerSeries.subst ![MvPowerSeries.X 0 ^ 2, MvPowerSeries.X 1 ^ 2,
            MvPowerSeries.X 0 ^ 3 * MvPowerSeries.X 2] downUpEvenGF :=
  PalindromeFold.main_identity

end
end MetaMathlibExt
