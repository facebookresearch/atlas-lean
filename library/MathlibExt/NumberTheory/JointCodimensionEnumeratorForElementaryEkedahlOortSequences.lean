/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Count
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Codimension distribution for elementary Ekedahl–Oort types
-/
namespace ElementaryTypeCodimensions
private def sh : ℕ → ℕ → List (List Bool)
  | 0, s => [List.replicate s true]
  | r + 1, 0 => [List.replicate (r + 1) false]
  | r + 1, s + 1 => (sh r (s + 1)).map (false :: ·) ++ (sh (r + 1) s).map (true :: ·)

private lemma shMem (r s : ℕ) (w : List Bool) :
    w ∈ sh r s ↔ w.count false = r ∧ w.count true = s := by
  induction r, s using sh.induct generalizing w with
  | case1 s =>
    simp only [sh, List.mem_singleton]; constructor
    · rintro rfl; simp [List.count_replicate]
    · rintro ⟨h, h'⟩; have hf : false ∉ w := List.count_eq_zero.mp h
      have ht : ∀ x ∈ w, x = true := by intro x hx; cases x <;> simp_all
      have e : w = List.replicate w.length true := List.eq_replicate_iff.mpr ⟨rfl, ht⟩
      exact
        e.trans
          (congrArg (List.replicate · true)
            ((List.count_eq_length.mpr (fun x hx => (ht x hx).symm)).symm.trans h'))
  | case2 r =>
    simp only [sh, List.mem_singleton]; constructor
    · rintro rfl; simp [List.count_replicate]
    · rintro ⟨h, h'⟩; have hf : true ∉ w := List.count_eq_zero.mp h'
      have ht : ∀ x ∈ w, x = false := by intro x hx; cases x <;> simp_all
      have e : w = List.replicate w.length false := List.eq_replicate_iff.mpr ⟨rfl, ht⟩
      exact
        e.trans
          (congrArg (List.replicate · false)
            ((List.count_eq_length.mpr (fun x hx => (ht x hx).symm)).symm.trans h))
  | case3 r s ih jh =>
    cases w with
    | nil => simp [sh]
    | cons a w => cases a <;> simp [sh, ih, jh]

private lemma shNodup (r s : ℕ) : (sh r s).Nodup := by
  induction r, s using sh.induct with
  | case1 s => simp [sh]
  | case2 r => simp [sh]
  | case3 r s h k =>
    rw [sh]
    apply
      List.Nodup.append (h.map (f := List.cons false) (fun _ _ e => (List.cons.inj e).2))
        (k.map (f := List.cons true) (fun _ _ e => (List.cons.inj e).2))
    intro x hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨b, _, e⟩ := List.mem_map.mp hy
    cases e

private def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private lemma triEq (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n h => simp only [tri]; nlinarith

private def area : List Bool → ℕ
  | [] => 0
  | b :: w => area w + if b then 0 else w.count true

private def cost : List Bool → ℕ
  | [] => 0
  | b :: w => cost w + if b then 0 else w.length + 1

private lemma twoCounts (w : List Bool) : w.count false + w.count true = w.length := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp_all <;> omega

private lemma costArea (w : List Bool) : cost w = tri (w.count false) + area w := by
  induction w with
  | nil => rfl
  | cons b w h => have l := twoCounts w; cases b <;> simp [cost, area, tri, h]; omega

private lemma leading (f : ℕ) (w : List Bool) :
    cost (List.replicate f true ++ w) = cost w := by
  induction f with
  | zero => rfl
  | succ f h => simpa [List.replicate_succ, cost] using h

private lemma concrete (f r s : ℕ) (w : List Bool) (h : w ∈ sh r s) :
    cost (List.replicate f true ++ false :: w) = (r + s + 1) + tri r + area w := by
  rw [leading, cost, costArea]; have ⟨x, y⟩ := (shMem _ _ _).mp h; have e := twoCounts w
  simp [x]; omega

private lemma areaSnoc (w : List Bool) (b : Bool) :
    area (w ++ [b]) = area w + (if b then w.count false else 0) := by
  induction w with
  | nil => cases b <;> rfl
  | cons a w h => cases a <;> cases b <;> simp_all [area, List.count_append]; omega

private lemma reflect (w : List Bool) :
    area w + area w.reverse = w.count true * w.count false := by
  induction w with
  | nil => rfl
  | cons a w h => cases a <;> simp [area, List.reverse_cons, areaSnoc] <;> nlinarith

private lemma constantArea (b : Bool) (n : ℕ) : area (List.replicate n b) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases b <;> simpa [area, List.replicate_succ, List.count_replicate] using ih

private lemma listed (r s : ℕ) : ∀ i, i ≤ r * s → ∃ w ∈ sh r s, area w = i := by
  induction r, s using sh.induct with
  | case1 s =>
    intro i h
    have hi : i = 0 := by simpa using h
    exact ⟨List.replicate s true, by simp [sh], (constantArea _ _).trans hi.symm⟩
  | case2 r =>
    intro i h
    have hi : i = 0 := by simpa using h
    exact ⟨List.replicate (r + 1) false, by simp [sh], (constantArea _ _).trans hi.symm⟩
  | case3 r s h k =>
    intro i hi; by_cases u : i ≤ (r + 1) * s
    · obtain ⟨w, hw, e⟩ := k _ u; exact ⟨true :: w, by simp [sh, hw], by simp [area, e]⟩
    · have hn : s + 1 ≤ i := by nlinarith
      have hu : i - (s + 1) ≤ r * (s + 1) := by rw [Nat.sub_le_iff_le_add]; nlinarith
      obtain ⟨w, hw, e⟩ := h _ hu
      exact
        ⟨false :: w, by simp [sh, hw], by
          have q := (shMem _ _ _).mp hw
          simp [area, e, q.2]; omega⟩

private def gauss (T : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | r + 1, s + 1 => T ^ (s + 1) * gauss T r (s + 1) + gauss T (r + 1) s

private lemma gen (r s T : ℕ) : ((sh r s).map fun w => T ^ area w).sum = gauss T r s := by
  induction r, s using sh.induct with
  | case1 s => simp [sh, gauss, constantArea]
  | case2 r => simp [sh, gauss, constantArea]
  | case3 r s ih
    jh =>
    simp only [sh, gauss, List.map_append, List.map_map, List.sum_append]; congr 1
    · rw [← ih, ← List.sum_map_mul_left]; apply congrArg List.sum
      apply List.map_congr_left; intro w hw; have q := (shMem _ _ _).mp hw
      simp [area, q.2, pow_add, mul_comm]

private def fibers (r s i : ℕ) : List (List Bool) :=
  (sh r s).filter fun w => area w = i

private lemma reflectFib (r s i : ℕ) (h : i ≤ r * s) :
    (fibers r s i).length = (fibers r s (r * s - i)).length := by
  have perm : ((fibers r s i).map List.reverse).Perm (fibers r s (r * s - i)) := by
    apply
      (List.perm_ext_iff_of_nodup
          (List.Nodup.map (f := List.reverse)
            (fun _ _ e => by simpa using congrArg List.reverse e)
            ((shNodup _ _).filter _))
          ((shNodup _ _).filter _)).mpr
    intro w; simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, shMem]
    constructor
    · rintro ⟨w, ⟨⟨a, b⟩, c⟩, rfl⟩; have z := reflect w; rw [a, b, Nat.mul_comm s r] at z
      simp [a, b]; omega
    · rintro ⟨⟨a, b⟩, c⟩; have z := reflect w; rw [a, b, Nat.mul_comm s r] at z
      exact ⟨w.reverse, ⟨by simpa using And.intro a b, by omega⟩, List.reverse_reverse _⟩
  simpa using perm.length_eq

private lemma sumsSucc (l : List ℕ) : (l.map Nat.succ).sum = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons a l h => simp [h]; omega

private def deficits (w : List Bool) : List ℕ :=
  (List.range w.length).map fun i => (w.take (i + 1)).count false

private lemma prefixCost (w : List Bool) : (deficits w).sum = cost w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · have h : deficits (false :: w) = 1 :: (deficits w).map Nat.succ := by
        simp [deficits, List.range_succ_eq_map, List.map_map, Function.comp_def]
      rw [h, List.sum_cons, sumsSucc, ih]; simp [deficits, cost]; omega
    · have h : deficits (true :: w) = 0 :: deficits w := by
        simp [deficits, List.range_succ_eq_map, List.map_map, Function.comp_def]
      simpa [h, cost] using ih

private lemma zeroFiber (r s : ℕ) :
    fibers r s 0 = [List.replicate s true ++ List.replicate r false] := by
  induction r, s using sh.induct with
  | case1 s => simp [fibers, sh, constantArea]
  | case2 r => simp [fibers, sh, constantArea]
  | case3 r s ih jh =>
    unfold fibers at *; rw [sh, List.filter_append, List.filter_map, List.filter_map]
    have empty :
      ((sh r (s + 1)).filter ((fun w => decide (area w = 0)) ∘ (false :: ·))) = [] := by
      apply List.filter_eq_nil_iff.mpr; intro w hw; have h := (shMem _ _ _).mp hw
      simp [area, h.2]
    rw [empty]; simp only [List.map_nil, List.nil_append]
    change
      (List.filter (fun w => decide (area w = 0)) (sh (r + 1) s)).map (true :: ·) = _
    rw [jh]; simp [List.replicate_succ]

private def statistic (w : List Bool) : ℕ :=
  (deficits w).sum

private lemma shifted (r s f T : ℕ) :
    ((sh r s).map fun w => T ^ statistic (List.replicate f true ++ false :: w)).sum =
      T ^ (r + s + 1 + tri r) * gauss T r s := by
  rw [← gen, ← List.sum_map_mul_left]; apply congrArg List.sum
  apply List.map_congr_left; intro w hw; change T ^ (deficits _).sum = _
  rw [prefixCost, concrete _ _ _ _ hw, pow_add]

private def cutoff (g : ℕ) : ℕ :=
  (((List.range g).flatMap fun r => (sh r (g - 1 - r)).map (false :: ·)).filter fun w =>
      cost w ≤ 2 * g - 2).length

private def fast : ℕ → ℕ → ℕ → List (List Bool)
  | 0, r, s => if r + s = 0 then [[]] else []
  | _ + 1, 0, s => [List.replicate s true]
  | _ + 1, r + 1, 0 => [List.replicate (r + 1) false]
  | n + 1, r + 1, s + 1 =>
    (fast n r (s + 1)).map (false :: ·) ++ (fast n (r + 1) s).map (true :: ·)

private lemma fastEq (n r s : ℕ) (h : r + s ≤ n) : fast n r s = sh r s := by
  induction n generalizing r s with
  | zero =>
    have e : r = 0 := by omega
    have d : s = 0 := by omega
    subst r; subst s; simp [fast, sh]
  | succ n ih =>
    cases r with
    | zero => simp [fast, sh]
    | succ r =>
      cases s with
      | zero => simp [fast, sh]
      | succ s => rw [fast, sh, ih _ _ (by omega), ih _ _ (by omega)]

private def quick (g : ℕ) : ℕ :=
  (((List.range g).flatMap fun r => (fast g r (g - 1 - r)).map (false :: ·)).filter
      fun w => cost w ≤ 2 * g - 2).length

private lemma cutoffEq (g : ℕ) : quick g = cutoff g := by
  have h :
    (List.range g).flatMap (fun r => (fast g r (g - 1 - r)).map (false :: ·)) =
      (List.range g).flatMap (fun r => (sh r (g - 1 - r)).map (false :: ·)) := by
    simp only [List.flatMap_def]; apply congrArg List.flatten
    apply List.map_congr_left; intro r hr
    rw [fastEq _ _ _ (by have q := List.mem_range.mp hr; omega)]
  unfold quick cutoff; rw [h]

private lemma cut (g : Fin 6) :
    cutoff (g.val + 5) = (![5, 7, 10, 14, 19, 25] : Fin 6 → ℕ) g := by
  rw [← cutoffEq]
  fin_cases g <;> decide +kernel

/--
**Codimensions at fixed $p$-rank and $a$-number.** An elementary Ekedahl–Oort sequence of
length $g\ge1$ is an integer function $\phi$ on $0,\ldots,g$ starting at zero whose
successive increments are zero or one. Put $f=\max\{i:\phi(i)=i\}$, $a=g-\phi(g)$, and
$C=g(g+1)/2-\sum_{i=1}^g\phi(i)$. For fixed $f<g$, let $m=g-f$ and $1\le a\le m$. The
codimension enumerator satisfies, for every natural number $T$,

$$\sum_{\phi\text{ with } f,a}T^{C}=T^{m+a(a-1)/2}{m-1\brack a-1}_T.$$

Here ${n\brack r}_T$ is the Gaussian binomial coefficient at $T$, determined by ${n\brack0}_T=1$,
zero for $r>n$, and ${n\brack r}_T={n-1\brack r}_T+T^{n-r}{n-1\brack r-1}_T$ for $1\le r\le
n$. The ordinary sequence $\phi(i)=i$ has $C=0$.

The values of $C$ that occur are exactly the integers from $m+a(a-1)/2$ to $m+(a-1)(2m-a)/2$;
each endpoint is attained once. For every integer $c$ in this range, the numbers of sequences
with $C=c$ and with $C=(a+1)m-c$ agree. With $f=0$ and $C\le2g-2$, the counts for
$g=5,6,7,8,9,10$ are respectively $5,7,10,14,19,25$.

Source: Valentijn Karemaker, [Geometry and arithmetic of moduli spaces of abelian varieties in positive characteristic](https://swc-math.github.io/aws/2024/2024KaremakerNotes.pdf#page=20), §2.4, Definition 2.46 and Theorem 2.51(1),(5),(6), pp. 18–20. The refined enumerator, its support, its symmetry, the endpoint multiplicities and the cutoff counts are derived here.
-/
public theorem joint_codimension_enumerator_for_elementary_ekedahl_oort_sequences
    (f r s : ℕ) :
    let m := r + s + 1
    let g := f + m
    let path (w : List Bool) : List Bool := List.replicate f true ++ false :: w
    let C (w : List Bool) : ℕ :=
      ((List.range w.length).map (fun i => (w.take (i + 1)).count false)).sum
    let J := m + r * (r + 1) / 2
    ∃ (paths : ℕ → ℕ → List (List Bool)) (G : ℕ → ℕ → ℕ → ℕ),
      (∀ x y,
          (paths x y).Nodup ∧ ∀ w, w ∈ paths x y ↔ w.count false = x ∧ w.count true = y) ∧
        (∀ T x y,
            G T 0 y = 1 ∧
              G T (x + 1) 0 = 1 ∧
                G T (x + 1) (y + 1) = T ^ (y + 1) * G T x (y + 1) + G T (x + 1) y) ∧
          (∀ T, ((paths r s).map fun w => T ^ C (path w)).sum = T ^ J * G T r s) ∧
            (∀ w ∈ paths r s,
                (path w).length = g ∧
                  (path w).count false = r + 1 ∧
                    (path w).takeWhile id = List.replicate f true) ∧
              (∀ c, (∃ w ∈ paths r s, C (path w) = c) ↔ J ≤ c ∧ c ≤ J + r * s) ∧
                (∀ i ≤ r * s,
                    ((paths r s).filter fun w => decide (C (path w) = J + i)).length =
                      ((paths r s).filter fun w =>
                          decide (C (path w) = J + (r * s - i))).length) ∧
                  ((paths r s).filter fun w => decide (C (path w) = J)).length = 1 ∧
                    ((paths r s).filter fun w => decide (C (path w) = J + r * s)).length =
                        1 ∧
                      (∀ n, C (List.replicate n true) = 0) ∧
                        ∀ k : Fin 6,
                          let d := k.val + 5
                          (((List.range d).flatMap fun a =>
                                    (paths a (d - 1 - a)).map (false :: ·)).filter
                                fun w => C w ≤ 2 * d - 2).length =
                            (![5, 7, 10, 14, 19, 25] : Fin 6 → ℕ) k := by
  intro m g path C J
  have base : J = r + s + 1 + tri r := by dsimp [J, m]; have e := triEq r; omega
  have val : ∀ w ∈ sh r s, C (path w) = J + area w := by
    intro w hw
    change (deficits _).sum = _; rw [prefixCost, concrete f r s w hw, base]
  have fiber :
    ∀ i, ((sh r s).filter fun w => decide (C (path w) = J + i)) = fibers r s i := by
    intro i; unfold fibers; apply List.filter_congr; intro w hw; rw [val w hw]; simp
  have zero : ((sh r s).filter fun w => decide (C (path w) = J)).length = 1 := by
    simpa only [Nat.add_zero, List.length_singleton] using
      congrArg List.length ((fiber 0).trans (zeroFiber r s))
  refine
    ⟨sh, gauss, fun x y => ⟨shNodup x y, shMem x y⟩, fun T x y => by simp [gauss], ?_, ?_,
      ?_, ?_, zero, ?_, ?_, ?_⟩
  · intro T; rw [base]; exact shifted r s f T
  · intro w hw; have ⟨a, b⟩ := (shMem _ _ _).mp hw; have z := twoCounts w
    dsimp [path, g, m]; simp [List.count_replicate, a]; omega
  · intro c; constructor
    · rintro ⟨w, hw, rfl⟩; have ⟨a, b⟩ := (shMem _ _ _).mp hw; have z := reflect w
      rw [a, b, Nat.mul_comm s r] at z; rw [val w hw]; omega
    · rintro ⟨h, j⟩; obtain ⟨w, hw, e⟩ := listed r s (c - J) (by omega)
      exact ⟨w, hw, by rw [val w hw, e]; omega⟩
  · intro i hi; rw [fiber, fiber]; exact reflectFib _ _ _ hi
  · have h := reflectFib r s 0 (by omega); rw [fiber]; simpa [zeroFiber] using h.symm
  · intro n; change (deficits _).sum = 0; rw [prefixCost]
    simpa only [List.append_nil] using (leading n []) |>.trans (show cost [] = 0 from rfl)
  · intro k; have e : ∀ w, C w = cost w := prefixCost; dsimp only
    simpa only [e, cutoff] using cut k


end ElementaryTypeCodimensions
