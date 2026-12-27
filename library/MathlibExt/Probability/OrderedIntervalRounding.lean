/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Int.Order.Lemmas
import Mathlib.Tactic

/-!
# Optimal finite-seed rounding for ordered intervals

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3(1), p. 169. Vadhan measures discrepancy over all events of
two fixed laws. Here the allowed tests are ordered intervals or prefixes, and the optimization
chooses a finite-seed approximation to a given rational target. The common-phase rounding and its
realization by a seed map follow the construction in the proof of Lemma 6.10, §6.1.2, p. 174
(not read; unverified), which the chapter notes, §6.5, p. 211, attribute to Kalai
(not read; unverified).
-/

@[expose] public section
namespace ProbabilityTheory.OrderedIntervalRounding
open Finset

/-- **Prefix counts of a uniform-seed generator.** Map $M$ equally likely seeds into an
ordered alphabet of $n$ points. At a cut $j$ from zero to $n$ inclusive, count the seeds
whose output index is strictly below $j$. Thus a half-open interval has count equal to the
difference between its two prefix counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, takes the supremum over all event discrepancies. We instead
consider the restricted class of ordered intervals. -/
def counts {M n : ℕ} (G : Fin M → Fin n) (j : Fin (n + 1)) : ℤ :=
  (univ.filter fun i ↦ (G i).val < j.val).card

/-- **Rounded cumulative counts at one phase.** Represent a target law by nondecreasing
integer prefix counts $C_j$ with endpoints $0,D$, where $D>0$. For seed count $M$ and phase
$0≤a<D$, round every $MC_j/D$ down after adding $a/D$. The same phase is used at every
cut.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, compares event probabilities. The common phase is the shared
rotation of evenly spaced points in the construction in the proof of Lemma 6.10, §6.1.2, p. 174
(not read; unverified), specialized to a finite rational target; the chapter notes, §6.5,
p. 211, attribute that proof to Kalai (not read; unverified). -/
def rounded {n : ℕ} (C : Fin (n + 1) → ℤ) (M D a : ℤ) (j : Fin (n + 1)) := (M*C j+a)/D

private theorem realize {M n : ℕ} (K : Fin (n + 1) → ℤ) (mono : Monotone K)
    (zero : K 0 = 0) (last : K (Fin.last n) = M) : ∃ G : Fin M → Fin n, counts G = K := by
  classical
  let ok (i : Fin M) (r : ℕ) := ∃ h : r < n+1, (i.val : ℤ) < K ⟨r,h⟩
  have ex (i : Fin M) : ∃ r, ok i r := ⟨n,Nat.lt_succ_self _,by
    change (i.val : ℤ) < K (Fin.last n); rw [last]; exact_mod_cast i.isLt⟩
  let b (i : Fin M) := Nat.find (ex i)
  have bn i : b i ≤ n := Nat.find_min' (ex i)
    ⟨Nat.lt_succ_self _,by change (_ : ℤ) < K (Fin.last n); rw [last]; exact_mod_cast i.isLt⟩
  have pos i : 0 < b i := by
    have h := Nat.find_spec (ex i); change ok i (b i) at h
    by_contra! z; have eq : b i = 0 := by omega
    rw [eq] at h; obtain ⟨hz,h⟩ := h; change (_ : ℤ) < K 0 at h; rw [zero] at h; omega
  let G (i : Fin M) : Fin n := ⟨b i-1,by have := bn i; have := pos i; omega⟩
  have iff' (i : Fin M) (j : Fin (n + 1)) : (G i).val < j.val ↔ (i.val : ℤ) < K j := by
    change b i-1 < j.val ↔ _; have pi := pos i
    constructor
    · intro h; obtain ⟨hb,hh⟩ := Nat.find_spec (ex i)
      apply hh.trans_le; apply mono; change b i ≤ j.val; omega
    · intro h; have := Nat.find_min' (ex i) (show ok i j.val from ⟨j.isLt,h⟩)
      change b i ≤ _ at this
      omega
  refine ⟨G,funext fun j ↦ ?_⟩
  have nn : 0 ≤ K j := zero ▸ mono (Fin.zero_le j)
  have le : K j ≤ M := last ▸ mono (Fin.le_last j)
  unfold counts; simp_rw [iff']
  have L (i : Fin M) : ((i.val:ℤ) < K j) ↔ i.val < (K j).toNat := by omega
  simp_rw [L]; rw [Fin.card_filter_val_lt,min_eq_right (by omega),Int.toNat_of_nonneg nn]

/-- **Every phase is realized by a deterministic generator.** For a nondecreasing integer
cumulative target $C$ on $n$ ordered atoms with $C_0=0,C_n=D>0$, and any $M$ finite seeds,
the rounded counts at a phase $0≤a<D$ are exactly the prefix counts of one map into the
alphabet. A zero target atom cannot receive a spurious jump in these counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, uses distributions on a common finite universe. The realization
of the rounded counts by a seed map follows the construction in the proof of Lemma 6.10,
§6.1.2, p. 174 (not read; unverified), which the chapter notes, §6.5, p. 211, attribute to Kalai
(not read; unverified). -/
theorem generator {M n : ℕ} (C : Fin (n + 1) → ℤ) (mono : Monotone C) {D a : ℤ}
    (hd : 0 < D) (zero : C 0 = 0) (last : C (Fin.last n) = D) (ha : 0 ≤ a) (hlt : a < D) :
    ∃ G : Fin M → Fin n, counts G = rounded C M D a := by
  apply realize
  · intro i j h; apply Int.ediv_le_ediv hd; gcongr; exact mono h
  · simp [rounded,zero,Int.ediv_eq_zero_of_lt ha hlt]
  · dsimp [rounded]; rw [last,add_comm,Int.add_mul_ediv_right _ _ hd.ne',
      Int.ediv_eq_zero_of_lt ha hlt]; simp

private def spread {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) :=
  univ.sup' univ_nonempty f - univ.inf' univ_nonempty f
private lemma swing {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) (i j : I) :
    f j-f i ≤ spread f := sub_le_sub (le_sup' _ (mem_univ _)) (inf'_le _ (mem_univ _))
private lemma extreme {I : Type*} [Fintype I] [Nonempty I] (f : I → ℤ) :
    ∃ i j, spread f = f j-f i := by
  obtain ⟨j,_,hj⟩ := exists_mem_eq_sup' univ_nonempty f
  obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty f
  exact ⟨i,j,by simp only [spread,hj,hi]⟩

/-- **Scaled worst error over all intervals.** At cut $j$ let $e_j=DK_j-MC_j$, where $K_j$
is a proposed seed count and $C_j$ a target count with denominator $D$. The worst absolute
error numerator of an interval is the largest $e_j$ minus the smallest. For $M,D>0$ divide
this integer by $MD$ to get the probability discrepancy, not total variation over all events.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, permits every event as a test. Here only intervals enter the
extremum, with an unnormalized integer numerator. -/
def loss {n : ℕ} (C K : Fin (n + 1) → ℤ) (M D : ℤ) : ℤ :=
  univ.sup' univ_nonempty (fun j ↦ D*K j-M*C j) - univ.inf' univ_nonempty (fun j ↦ D*K j-M*C j)

/-- **An actual interval attains the reported discrepancy.** For integer target and generated
prefix counts on $n$ atoms, the error numerator at the two cuts $i≤j$ is the absolute value
of $D(K_j-K_i)-M(C_j-C_i)$. Its maximum over all ordered cut pairs is exactly the loss,
including when every error is zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, motivates bounding test-event errors. The range-of-prefix-errors
identity for the interval class is established here. -/
theorem intervals {n : ℕ} (C K : Fin (n + 1) → ℤ) (M D : ℤ) :
    let err (i j : Fin (n + 1)) := |D*(K j-K i)-M*(C j-C i)|
    (∀ i j, err i j ≤ loss C K M D) ∧ ∃ i j, i ≤ j ∧ err i j = loss C K M D := by
  intro err; let f j := D*K j-M*C j
  have E (i j) : err i j = |f j-f i| := by dsimp only [err,f]; congr 1; ring
  have bound (i j) : err i j ≤ loss C K M D := by
    rw [E,abs_le]; exact ⟨by have H := swing f j i; change -(spread f) ≤ _; omega,swing f i j⟩
  refine ⟨bound,?_⟩; obtain ⟨i,j,H⟩ := extreme f
  have pos : 0 ≤ spread f := by simpa using swing f i i
  rcases le_total i j with h|h
  · exact ⟨i,j,h,by rw [E,← H,abs_of_nonneg pos]; rfl⟩
  · refine ⟨j,i,h,?_⟩; rw [E,abs_of_nonpos (by omega : f i-f j ≤ 0)]; change _ = spread f; omega

/-- **Length of the wraparound residue gap at a phase.** Place all residues $MC_j\bmod D$ on
a circle of circumference $D$. Shift them by $a$ modulo $D$. The unoccupied arc between the
largest shifted residue and the smallest across the cut has length $D-(\max r-\min r)$.
Repeated residues contribute no extra gap; if there is one distinct residue its gap is $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, defines event discrepancy, not a residue geometry. This gap is
used in the finite-seed optimization here. -/
def gap {n : ℕ} (C : Fin (n + 1) → ℤ) (M D a : ℤ) : ℤ :=
  D - (univ.sup' univ_nonempty (fun j ↦ (M*C j+a)%D) -
    univ.inf' univ_nonempty (fun j ↦ (M*C j+a)%D))

private theorem phase_loss {n : ℕ} (C : Fin (n + 1) → ℤ) (M D a : ℤ) (hd : 0 < D) :
    loss C (rounded C M D a) M D = D-gap C M D a ∧ D-gap C M D a < D := by
  let r j := (M*C j+a)%D
  let e j := D*rounded C M D a j-M*C j
  have E j : e j = a-r j := by
    dsimp [e,rounded,r]; have eq := Int.emod_add_mul_ediv (M*C j+a) D; omega
  have neg : spread e = spread r := by
    obtain ⟨i,j,he⟩ := extreme e; obtain ⟨k,l,hr⟩ := extreme r
    apply le_antisymm
    · rw [he,E,E]; linarith only [swing r j i]
    · rw [hr]; have H := swing e l k; rw [E,E] at H; linarith only [H]
  have ident : D-gap C M D a = spread r := by change D-(D-spread r) = _; ring
  rw [ident]; refine ⟨neg,?_⟩; obtain ⟨i,j,H⟩ := extreme r
  rw [H]; have p := Int.emod_nonneg (M*C i+a) hd.ne'; have q := Int.emod_lt_of_pos (M*C j+a) hd
  dsimp only [r]; omega

/-- **Sharp interval-test error and all strictly subunit candidates.** For a finite ordered
alphabet let integer target counts grow from zero to $D>0$. For $M$ uniform seeds, maximize
the wraparound gap over the $D$ phases and round all prefixes at the winning phase. One map
attains loss $D-\max_a\mathrm{gap}(a)$ and no map does better. In fact every map of scaled
loss strictly below $D$ already has the prefix counts of one phase; hence this search misses
no optimal count table.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, optimizes the distinguishing event for given laws. This different
optimization chooses a finite-seed law to match one known target on intervals. -/
theorem optimal {M n : ℕ} (C : Fin (n + 1) → ℤ) (mono : Monotone C) {D : ℕ}
    (hd : 0 < D) (zero : C 0 = 0) (last : C (Fin.last n) = D) :
    (∀ G : Fin M → Fin n, loss C (counts G) M D < D → ∃ a : Fin D,
      counts G = rounded C M D a.val) ∧
    ∃ a : Fin D, (∀ b : Fin D, gap C M D b.val ≤ gap C M D a.val) ∧
      ∃ G : Fin M → Fin n, counts G = rounded C M D a.val ∧
        (∀ G' : Fin M → Fin n, loss C (counts G) M D ≤ loss C (counts G') M D) ∧
        loss C (counts G) M D = D-gap C M D a.val := by
  classical
  have hd' : (0:ℤ) < D := by exact_mod_cast hd
  let classify (G : Fin M → Fin n) (small : loss C (counts G) M D < D) :
      ∃ a : Fin D, counts G = rounded C M D a.val := by
    let e j := D*counts G j-M*C j
    obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty e
    have Mx j : e j ≤ e i := hi ▸ le_sup' e (mem_univ j)
    have ez : e 0 = 0 := by simp [e,counts,zero]
    have lo : 0 ≤ e i := ez ▸ Mx 0
    have hsmall j : e i-e j < D := (swing e j i).trans_lt small
    have up := hsmall 0; rw [ez,sub_zero] at up
    let a : Fin D := ⟨(e i).toNat,by omega⟩
    refine ⟨a,funext fun j ↦ ?_⟩; dsimp only [rounded]; symm; apply (Int.ediv_eq_iff_of_pos hd').mpr
    have A : (a.val : ℤ) = e i := Int.toNat_of_nonneg lo
    rw [A]; have b := Mx j; have c := hsmall j; dsimp only [e] at b c; constructor <;> nlinarith
  refine ⟨classify,?_⟩; have : Nonempty (Fin D) := ⟨0,hd⟩
  obtain ⟨a,_,ha⟩ := univ.exists_max_image (fun a : Fin D ↦ gap C M D a.val) univ_nonempty
  obtain ⟨G,hG⟩ := generator (M := M) (a := (a.val : ℤ)) C mono hd' zero last
    (by exact_mod_cast a.val.zero_le)
    (by exact_mod_cast a.isLt)
  have L x := phase_loss C M D x hd'
  refine ⟨a,fun b ↦ ha b (mem_univ _),G,hG,?_,by rw [hG]; exact (L _).1⟩
  intro G'; rw [hG,(L _).1]; by_cases h : loss C (counts G') M D < D
  · obtain ⟨b,hb⟩ := classify G' h; rw [hb,(L _).1]; exact sub_le_sub_left (ha b (mem_univ _)) _
  · exact (L _).2.le.trans (le_of_not_gt h)


/-- **One phase simultaneously minimizes each prefix error.** For a rational target with
integer prefix counts nondecreasing from zero to $D>0$ and any finite number $M$ of seeds,
choose phase $\lfloor D/2\rfloor$. One deterministic generator then attains the smallest
absolute discrepancy at *every* prefix: at each cut no integer count, hence no competing map,
has a strictly smaller scaled error. Twice each scaled prefix discrepancy is at most $D$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169, takes a maximum over events. The simultaneous closest-prefix
construction is proved here. -/
theorem prefixes {M n : ℕ} (C : Fin (n + 1) → ℤ) (mono : Monotone C) {D : ℤ}
    (hd : 0 < D) (zero : C 0 = 0) (last : C (Fin.last n) = D) :
    ∃ G : Fin M → Fin n, counts G = rounded C M D (D/2) ∧ ∀ j,
      2*|D*counts G j-M*C j| ≤ D ∧ ∀ z : ℤ, |D*counts G j-M*C j| ≤ |D*z-M*C j| := by
  obtain ⟨G,hG⟩ := generator (M := M) (a := D/2) C mono hd zero last (by omega) (by omega)
  refine ⟨G,hG,fun j ↦ ?_⟩
  let x := (M:ℤ)*C j; let p := counts G j
  have defp : (x+D/2)/D = p := by rw [show p = rounded C M D (D/2) j from congrFun hG j]; rfl
  have ⟨lo,hi⟩ := (Int.ediv_eq_iff_of_pos hd).mp defp
  rw [mul_comm p D] at lo hi; change 2*|D*p-x| ≤ D ∧ _
  have close : 2*|D*p-x| ≤ D := by
    rcases le_total (D*p) x with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; omega
  refine ⟨close,fun z ↦ ?_⟩; change |D*p-x| ≤ |D*z-x|
  rcases lt_trichotomy z p with l | rfl | l
  · have step := mul_le_mul_of_nonneg_left (show z+1 ≤ p by omega) hd.le
    have H := neg_le_abs (D*z-x); rw [mul_add,mul_one] at step
    have A := le_abs_self (D*p-x); omega
  · rfl
  · have step := mul_le_mul_of_nonneg_left (show p+1 ≤ z by omega) hd.le
    have H := le_abs_self (D*z-x); rw [mul_add,mul_one] at step
    have A := neg_le_abs (D*p-x); omega

/-- **Exact matching and the divisibility obstruction.** A finite ordered target with integer
prefix counts $C_j$, denominator $D>0$, and a uniform seed set of size $M$ can be matched on
all intervals with zero scaled discrepancy exactly when $D$ divides every $MC_j$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Lemma 6.3(1), p. 169, states the zero-distance condition for probability laws. The
divisibility criterion concerns their realization with a fixed uniform seed size. -/
theorem exact_iff {M n : ℕ} (C : Fin (n + 1) → ℤ) (mono : Monotone C) {D : ℤ}
    (hd : 0 < D) (zero : C 0 = 0) (last : C (Fin.last n) = D) :
    (∃ G : Fin M → Fin n, loss C (counts G) M D = 0) ↔ ∀ j, D ∣ M*C j := by
  constructor
  · rintro ⟨G,h⟩ j; have H := (intervals C (counts G) M D).1 0 j; rw [h] at H
    have z : counts G 0 = 0 := by simp [counts]
    dsimp only at H; rw [zero,z,sub_zero,sub_zero] at H
    have E := abs_nonpos_iff.mp H; exact ⟨counts G j, (sub_eq_zero.mp E).symm⟩
  · intro div; obtain ⟨G,hG⟩ := generator (M := M) (a := 0) C mono hd zero last le_rfl hd
    have Z (i) : D*counts G i-M*C i = 0 := by
      rw [hG]; dsimp only [rounded]; rw [add_zero,Int.mul_ediv_cancel' (div i),sub_self]
    exact ⟨G,by simp [loss,Z]⟩

end ProbabilityTheory.OrderedIntervalRounding
