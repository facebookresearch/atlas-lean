/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.AMSSketch
public import MathlibExt.Probability.MedianOfMeans
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Nat.Log
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
# Confidence and counter space for the sign sketch

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), pp. 75–76.
Vadhan asks for one-percent relative error with high constant success and logarithmic overhead in
the failure probability. The finite general parameters, implementation invariants and range
budgets are proved here using the merged variance result. -/

@[expose] public section

namespace MathlibExt.Probability.Streaming.AMS.Confidence

open Finset MeasureTheory ProbabilityTheory MathlibExt.Probability.MedianOfMeans
variable {ι S J Ω : Type*} {r t : ℕ}
private abbrev sign (b : Bool) : ℤ := if b then 1 else -1

/-- **Online signed counter vector.**
For each update $(a,v)$ and each cell $j$, evaluate the hash of $a$ at its retained seed
and add $v$ times its sign. This left fold starts from any supplied state, not from a
histogram or a buffered list of previous updates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76;
the exercise describes unit arrivals. Here the same counter bank processes integer increments. -/
def run (h : S → ι → Bool) (seed : J → S) (z : J → ℤ) (l : List (ι × ℤ)) : J → ℤ :=
  l.foldl (fun c u j ↦ c j + u.2 * (if h (seed j) u.1 then 1 else -1)) z

/-- **Net frequency after insertions and deletions.**
Sum the increments at a given key. These signed net counts, not the total variation of the
stream, determine the second moment being estimated.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76;
the source counts occurrences. Net frequency is the signed analogue used here. -/
def net [DecidableEq ι] (l : List (ι × ℤ)) (i : ι) : ℤ :=
  (l.map fun u ↦ if i = u.1 then u.2 else 0).sum

/-- **Linear invariant and chunk merging.**
The key alphabet is finite. For each key multiply its final net count by the sign fixed by that
cell's seed. Their sum is exactly the change in that cell. Two chunks processed from zero with
the same seeds can therefore be combined by componentwise addition, with no rereading of updates.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76;
the counter rule is given there. The signed fold invariant and merge formula are checked here. -/
theorem invariant [Fintype ι] [DecidableEq ι] (h : S → ι → Bool) (seed : J → S)
    (l u : List (ι × ℤ)) (z : J → ℤ) (j : J) :
    run h seed z l j = z j + ∑ i, net l i * (if h (seed j) i then 1 else -1) ∧
    run h seed 0 (l ++ u) j = run h seed 0 l j + run h seed 0 u j := by
  have eq (v : List (ι × ℤ)) (c : J → ℤ) : run h seed c v j = c j +
      ∑ i, net v i * sign (h (seed j) i) := by
    induction v generalizing c with
    | nil => simp [run, net]
    | cons a v ih =>
      rw [show run h seed c (a :: v) = run h seed (fun k ↦ c k + a.2 * sign (h (seed k) a.1)) v
        from rfl, ih]
      simp only [net, List.map_cons, List.sum_cons, add_mul, ite_mul, zero_mul, sum_add_distrib,
        sum_ite_eq', mem_univ, ite_true, add_assoc]
  refine ⟨eq _ _, ?_⟩
  rw [run, List.foldl_append]; change run h seed (run h seed 0 l) u j = _
  rw [eq u, eq u (0 : J → ℤ)]; simp

/-- **Absolute traffic bounds each counter.**
Starting from zero, the magnitude of any counter is bounded by the sum of the magnitudes
of the increments. Applied at each prefix this gives a safe signed capacity despite later
cancellation. For unit updates this sum is just stream length.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, p. 76;
the source gives logarithmic counter space for unit updates. This bound uses absolute traffic for
general increments. -/
theorem capacity (h : S → ι → Bool) (seed : J → S) (l : List (ι × ℤ)) (j : J) :
    (run h seed 0 l j).natAbs ≤ (l.map fun u ↦ u.2.natAbs).sum := by
  suffices H : ∀ c : J → ℤ, (run h seed c l j).natAbs ≤
      (c j).natAbs + (l.map fun u ↦ u.2.natAbs).sum by simpa using H 0
  induction l with
  | nil => simp [run]
  | cons a l ih =>
    intro c; let d k := c k + a.2 * sign (h (seed k) a.1)
    change (run h seed d l j).natAbs ≤ _; apply (ih d).trans
    have H := Int.natAbs_add_le (c j) (a.2 * sign (h (seed j) a.1))
    cases hh : h (seed j) a.1 <;> simp [d, sign, hh] at * <;> omega

/-- **Readout of a single group of counters.**
Square the integer magnitudes and sum them. Dividing this nonnegative integer numerator
by the positive group size gives the block mean without any rounding of its value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3), p. 76;
this exactly represents the average of counter squares used in the problem. -/
def numerator (z : Fin t → ℤ) : ℕ := ∑ j, (z j).natAbs ^ 2

/-- **Integer upper median of block numerators.**
Sort the block indices by their integer numerators and select index $\lfloor r/2\rfloor$.
For an even positive number of blocks this chooses the upper middle value. All blocks
share the same denominator, so one division by $t$ at output suffices.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(4), p. 76;
the exercise asks to amplify confidence. This finite selection and tie convention implement the
median here. -/
def middle (v : Fin r → ℕ) : ℕ := ((List.ofFn v).mergeSort).getD (r / 2) 0

private lemma many [NeZero r] (v : Fin r → ℕ) (a b : ℝ)
    (hm : (middle v : ℝ) / t ∉ Set.Icc a b) :
    r ≤ 2 * (univ.filter fun j ↦ (v j : ℝ) / t ∉ Set.Icc a b).card := by
  let m : Fin r := ⟨r/2, Nat.div_lt_self (NeZero.pos r) (by decide)⟩
  let e := Tuple.sort v
  have mono : Monotone (fun i ↦ (v (e i) : ℝ)/t) := fun _ _ h ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Tuple.monotone_sort v h) (Nat.cast_nonneg _)
  have H (U : Finset (Fin r)) (hU : ∀ i ∈ U, (v (e i) : ℝ) / t ∉ Set.Icc a b) :
      U.card ≤ (univ.filter fun j ↦ (v j : ℝ) / t ∉ Set.Icc a b).card := by
    rw [← card_image_of_injective U e.injective]; apply card_le_card
    intro j hj; obtain ⟨i,hi,rfl⟩ := mem_image.mp hj; exact mem_filter.mpr ⟨mem_univ _, hU i hi⟩
  have hs : (List.ofFn v).mergeSort = List.ofFn (v ∘ e) := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ ↦ le_antisymm)
    · simpa only [decide_eq_true_eq] using List.pairwise_mergeSort
        (le := fun i j : ℕ ↦ decide (i ≤ j)) (by simp; omega) (by simp; omega) (List.ofFn v)
    · exact List.pairwise_ofFn.mpr (fun _ _ hij ↦ Tuple.monotone_sort v hij.le)
    · exact (List.mergeSort_perm ..).trans (e.ofFn_comp_perm v).symm
  rw [middle, hs, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact m.isLt),
    List.getElem_ofFn] at hm
  change ¬ (a ≤ (v (e m) : ℝ)/t ∧ _ ≤ b) at hm
  by_cases lo : (v (e m) : ℝ)/t < a
  · have K := H (Iic m) fun i hi h ↦ (lo.not_ge (h.1.trans (mono (mem_Iic.mp hi))))
    rw [Fin.card_Iic] at K; dsimp [m] at K; omega
  · have hi : b < (v (e m) : ℝ)/t := lt_of_not_ge (fun h ↦ hm ⟨le_of_not_gt lo,h⟩)
    have K := H (Ici m) fun i hj h ↦ hi.not_ge ((mono (mem_Ici.mp hj)).trans h.2)
    rw [Fin.card_Ici] at K; dsimp [m] at K; omega

/-- **Second moment of net frequencies.**
The key alphabet is finite. Sum the squares of all final signed counts. This nonnegative real
target can vanish on a nonempty stream because of cancellations, in which case every counter is
exactly zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6, pp. 75–76;
this extends the source's insertion-only target to signed frequencies. -/
noncomputable def moment [Fintype ι] [DecidableEq ι] (l : List (ι × ℤ)) : ℝ :=
  ∑ i, (net l i : ℝ)^2

/-- **Unit insertions recover the ordinary frequency moment.**
When every occurrence has increment one, the signed target is precisely the merged AMS
insertion-stream target; thus the confidence estimates apply directly to the original task.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76;
the exercise uses ordinary counts, identified here with this implementation's unit-update case. -/
theorem insertions [Fintype ι] [DecidableEq ι] (l : List ι) :
    moment (l.map fun i ↦ (i,1)) = secondMoment l := by
  have cnt (i : ι) : net (l.map fun j ↦ (j,1)) i = (l.count i : ℤ) := by
    induction l with
    | nil => simp [net]
    | cons a l ih => simp only [net, List.map_cons, List.sum_cons, List.count_cons] at *
                     rw [ih]; by_cases e : i = a <;> simp [e, Ne.symm, add_comm]
  simp [moment, secondMoment, freq, cnt]

private noncomputable abbrev X [Fintype ι] [DecidableEq ι] (h : S → ι → Bool)
    (l : List (ι × ℤ)) (s : S) := (∑ i, (net l i : ℝ) * (sign (h s i) : ℝ))^2

/-- **Arithmetic block estimate from the online state.**
Start the $t$ counters at zero, run them through the stream, then divide their integer
numerator by $t$. Positive $t$ will be assumed in the probability bounds.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3), p. 76;
this is the mean readout for the signed online implementation. -/
noncomputable def block (h : S → ι → Bool) (s : Fin t → S) (l : List (ι × ℤ)) : ℝ :=
  numerator (run h s 0 l) / (t:ℝ)

private lemma linear [Fintype ι] [DecidableEq ι] (h : S → ι → Bool) (s : Fin t → S)
    (l : List (ι × ℤ)) : block h s l = (t:ℝ)⁻¹ * ∑ j, X h l (s j) := by
  simp only [block, numerator, Nat.cast_sum, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs,
    (invariant h s l [] 0 _).1, Pi.zero_apply, zero_add, Int.cast_sum, Int.cast_mul,
    div_eq_inv_mul, X]

variable [MeasurableSpace Ω] [MeasurableSpace S] {μ : Measure Ω}

/-- **Seed assumptions for one group.**
On the given probability space the $t$ measurable seeds are pairwise independent. For
each individual seed, the evaluated signs on distinct keys are unbiased and four-wise
independent. These are different requirements: reusing one random hash in all cells is
not justified by its four-wise independence across keys.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3), p. 76;
the seed assumptions needed for averaging, and the weaker pairwise requirement across cells, are
explicit here. -/
structure RowLaw (h : S → ι → Bool) (s : Fin t → Ω → S) (μ : Measure Ω) : Prop where
  measurable : ∀ j, Measurable (s j)
  unbiased : ∀ j i, (∫ w, (if h (s j w) i then (1:ℝ) else -1) ∂μ) = 0
  four : ∀ j, FourWiseIndependent (fun i w ↦ if h (s j w) i then (1:ℝ) else -1) μ
  cells : Pairwise fun j k ↦ IndepFun (s j) (s k) μ

variable [Finite S] [MeasurableSingletonClass S] [Fintype ι] [DecidableEq ι]
variable [IsProbabilityMeasure μ]

/-- **Exact variance and relative-error tail of the online block.**
Use finite key and seed alphabets with measurable singleton seeds on a probability space. Each
cell chooses a measurable seed; the cells are pairwise independent and each hash supplies
unbiased, four-wise independent signs. For positive $t$ and tolerance $ε>0$, the block is
unbiased. Its variance is the exact single-sketch variance divided by $t$, even with only
pairwise-independent cell seeds. The probability of strict relative error beyond $ε$ is at most
$2/(tε^2)$. The closed accuracy interval includes its endpoints and is the singleton zero when
the net vector vanishes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(1)–(3), p. 76;
the questions ask about a sign square and one-percent accuracy. Here the merged AMS moment
identities are applied to signed frequencies and then to the actual counter mean. -/
theorem block_tail [NeZero t] (h : S → ι → Bool) (s : Fin t → Ω → S) (H : RowLaw h s μ)
    (l : List (ι × ℤ)) {ε : ℝ} (he : 0 < ε) :
    let F := moment l; let Y := fun w ↦ block h (fun j ↦ s j w) l
    (∫ w, Y w ∂μ) = F ∧ variance Y μ =
      (2 * ∑ i, ∑ j ∈ univ.erase i, (net l i : ℝ)^2 * (net l j : ℝ)^2) / t ∧
    μ.real {w | Y w ∉ Set.Icc (F - ε*F) (F + ε*F)} ≤ 2/(t*ε^2) := by
  intro F Y; let Z (j : Fin t) := X h l ∘ s j
  let V := 2 * ∑ i, ∑ j ∈ univ.erase i, (net l i : ℝ)^2 * (net l j : ℝ)^2
  have eq : Y = fun w ↦ (t:ℝ)⁻¹ * ∑ j, Z j w := funext fun w ↦ linear ..
  have ht : (0:ℝ) < t := Nat.cast_pos.mpr (NeZero.pos t)
  have hm j : Measurable (Z j) := (measurable_of_countable _).comp (H.measurable j)
  have hL j : MemLp (Z j) 2 μ := by
    obtain ⟨C,hC⟩ := (Set.finite_range (fun z : S ↦ ‖X h l z‖)).bddAbove
    exact MemLp.of_bound (hm j).aestronglyMeasurable C (.of_forall fun w ↦ hC ⟨s j w,rfl⟩)
  let σ (j : Fin t) (i : ι) (w : Ω) : ℝ := if h (s j w) i then 1 else -1
  have mσ j i : Measurable (σ j i) :=
    (measurable_of_countable (fun z ↦ if h z i then (1:ℝ) else -1)).comp (H.measurable j)
  have hσ j i w : σ j i w = 1 ∨ σ j i w = -1 := by dsimp [σ]; split_ifs <;> simp
  have zσ j : Z j = fun w ↦ (∑ i, (net l i : ℝ)*σ j i w)^2 := by
    ext w; simp [Z, X, sign, σ, Function.comp_apply, apply_ite (fun z : ℤ ↦ (z:ℝ))]
  have meanZ j : ∫ w, Z j w ∂μ = F := by
    rw [zσ]; exact integral_sq_weightedSum (mσ j) (hσ j) (H.unbiased j) (H.four j) _
  have varZ j : variance (Z j) μ = V := by
    rw [zσ]; exact variance_sq_weightedSum (mσ j) (hσ j) (H.unbiased j) (H.four j) _
  have EY : ∫ w, Y w ∂μ = F := by
    rw [eq, integral_const_mul, integral_finsetSum _ fun j _ ↦ (hL j).integrable (by norm_num)]
    simp [meanZ, nsmul_eq_mul, ht.ne']
  have vy : variance Y μ = V/t := by
    rw [eq, variance_const_mul, show (fun w ↦ ∑ j, Z j w) = ∑ j, Z j by ext w; simp]
    rw [IndepFun.variance_sum (fun j _ ↦ hL j) (fun _ _ _ _ hj ↦
      (H.cells hj).comp (measurable_of_countable (X h l)) (measurable_of_countable _))]
    simp [varZ, nsmul_eq_mul]; field_simp
  refine ⟨EY, vy, ?_⟩
  have hF : 0 ≤ F := sum_nonneg (fun i _ ↦ sq_nonneg _)
  rcases hF.eq_or_lt with hz | hf
  · have z (i : ι) := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (net l i : ℝ))).mp
        hz.symm i (mem_univ _)
    have yz (w : Ω) : Y w = 0 := by simp [eq, zσ, show ∀ i, (net l i : ℝ) = 0 by simpa using z]
    suffices 0 ≤ (2 : ℝ) / (t * ε ^ 2) by simpa [yz, ← hz] using this
    positivity
  · have hy : MemLp Y 2 μ := eq ▸ (memLp_finsetSum univ (fun j _ ↦ hL j)).const_mul _
    have Hc := meas_ge_le_variance_div_sq hy (mul_pos he hf); rw [EY, vy] at Hc
    have hv : V ≤ 2*F^2 := by
      rw [← varZ 0, zσ]; exact variance_sq_weightedSum_le (mσ 0) (hσ 0) (H.unbiased 0) (H.four 0) _
    apply (measureReal_mono (s₂ := {w | ε*F ≤ |Y w - F|}) ?_ (measure_ne_top μ _)).trans
      ((ENNReal.toReal_mono ENNReal.ofReal_ne_top Hc).trans ?_)
    · intro w hw; change _ ≤ |_ - _|; by_contra! h'; exact hw ⟨by linarith [(abs_lt.mp h').1],
        by linarith [(abs_lt.mp h').2]⟩
    · rw [ENNReal.toReal_ofReal (by dsimp [V]; positivity)]; field_simp; nlinarith only [hv]

/-- **Upper median read from the entire counter bank.**
Rows index independent groups; columns index the copies averaged in each group. Rank the
integer numerators first, then divide the selected one by the common positive column count.
This preserves ties and avoids rounding or floating-point comparisons.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(4), p. 76;
this particular median of the counter-square means implements the requested confidence
amplification. -/
noncomputable def readout (z : Fin r × Fin t → ℤ) : ℝ :=
  middle (fun g ↦ numerator fun j ↦ z (g,j)) / (t:ℝ)

/-- **Relative confidence for a single-pass bank.**
Use positive row and column counts, finite key and seed alphabets, and a probability space with
measurable singleton seeds. The signs for each seed are unbiased and four-wise independent, with
pairwise-independent measurable seeds within each row. For positive accuracy $ε$, use at least
$\lceil16/ε^2\rceil$ columns per row. Suppose each row satisfies the sign and seed assumptions of
`RowLaw` and the row seed vectors are mutually independent. After one pass, the probability of
missing the closed relative-error interval is at most $e^{-9r/32}$. For $0<δ<1$, rounding the row
count up from $(32/9)\ln(1/δ)$ gives failure at most $δ$. These bounds include zero net frequency
and even row counts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76;
the book asks for 1% at 0.99 and logarithmic amplification. These general relative-error constants
and signed-stream estimates are derived here. -/
theorem confidence [NeZero r] [NeZero t] (h : S → ι → Bool) (s : Fin r → Fin t → Ω → S)
    (law : ∀ g, RowLaw h (s g) μ) (ind : iIndepFun (fun g w j ↦ s g j w) μ)
    (l : List (ι × ℤ)) {ε : ℝ} (he : 0 < ε) (ht : ⌈16 / ε ^ 2⌉₊ ≤ t) :
    let F := moment l
    let fail := μ.real {w | readout (run h (fun p ↦ s p.1 p.2 w) 0 l) ∉ Set.Icc (F-ε*F) (F+ε*F)}
    fail ≤ Real.exp (-9*r/32) ∧ ∀ δ : ℝ, δ ∈ Set.Ioo 0 1 →
      ⌈32/9*Real.log (1/δ)⌉₊ ≤ r → fail ≤ δ := by
  intro F fail; let Y g w := block h (fun j ↦ s g j w) l
  have Yind : iIndepFun Y μ := ind.comp (fun _ seeds ↦ block h seeds l)
    (fun _ ↦ measurable_of_countable _)
  have Ym g : Measurable (Y g) := (measurable_of_countable (fun seeds ↦ block h seeds l)).comp
    (Measurable.of_eval (fun j ↦ (law g).measurable j))
  have hnum : 16 ≤ (t:ℝ)*ε^2 := (div_le_iff₀ (sq_pos_of_pos he)).mp (Nat.ceil_le.mp ht)
  have Ybad g := (block_tail h (s g) (law g) l he).2.2
  have H := measureReal_two_mul_card_bad_ge_le Yind Ym (fun g ↦
    (Ybad g).trans (show 2/((t:ℝ)*ε^2) ≤ 1/8 by rw [div_le_iff₀ (by positivity)]; linarith))
  have bound : fail ≤ Real.exp (-9*r/32) := by
    apply (measureReal_mono (μ := μ) ?_ (measure_ne_top μ _)).trans H
    intro w hw
    let z := run h (fun p : Fin r × Fin t ↦ s p.1 p.2 w) 0 l
    let nums g := numerator fun j ↦ z (g,j)
    have same (g : Fin r) : Y g w = (nums g : ℝ)/t := by
      dsimp only [Y, block, nums]; congr 2; apply congrArg numerator; funext j
      simp only [z, (invariant h _ l [] 0 _).1, Pi.zero_apply]
    change r ≤ 2 * (univ.filter fun g ↦ Y g w ∉ _).card
    simp only [same]; exact many nums _ _ hw
  refine ⟨bound, fun δ hd hr ↦ bound.trans ?_⟩
  rw [← Real.exp_log hd.1, Real.exp_le_exp]
  have K := Nat.ceil_le.mp hr; rw [one_div, Real.log_inv] at K; linarith

/-- **Numerical specialization for the unamplified mean.**
Use a finite key alphabet and a finite seed alphabet with measurable singletons on a probability
space. The measurable cell seeds are pairwise independent, and each seed supplies unbiased,
four-wise independent signs. A mean of two million sign squares has relative error at most one
percent outside an event of probability at most one percent. No independence between groups is
needed for this one-block assertion; the column count is independent of the stream and universe.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3), p. 76;
this supplies a sufficient explicit constant for its question, not an optimal count. -/
theorem one_percent (h : S → ι → Bool) (s : Fin 2000000 → Ω → S) (H : RowLaw h s μ)
    (l : List (ι × ℤ)) : let F := moment l
    μ.real {w | block h (fun j ↦ s j w) l ∉ Set.Icc (F - 1/100*F) (F + 1/100*F)} ≤ 1/100 := by
  exact (block_tail h s H l (by norm_num : (0:ℝ)<1/100)).2.2.trans (by norm_num)

/-- **Bit capacity of seeds, signed counters and block numerators.**
Assume the prefix traffic is at most $W$ and each fixed seed has $b$ bits. The persistent
bank fits in $rt(b+\lceil\log_2(2W+1)\rceil)$ bits. Each block numerator is at most
$tW^2$, and there are exactly $rt$ seed evaluations per update. This charges the supplied
seed representation; a short-seed hash family and machine-level runtime are not proved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76;
the source describes asymptotic space for hash seeds and counters on insertions. The finite signed
capacities here are conditional on the supplied seed width. -/
theorem storage (r t b W : ℕ) : let K := r*t*(b + Nat.clog 2 (2*W+1))
    Nonempty (((Fin r × Fin t) → (Fin b → Bool) × ↥(Icc (-(W:ℤ)) W)) ↪ (Fin K → Bool)) ∧
    (∀ z : Fin t → ℤ, (∀ j, (z j).natAbs ≤ W) → numerator z ≤ t*W^2) ∧
    Fintype.card (Fin r × Fin t) = r*t := by
  intro K; refine ⟨Function.Embedding.nonempty_of_card_le ?_, ?_, by simp⟩
  · have hc : (Icc (-(W:ℤ)) W).card = 2*W+1 := by rw [Int.card_Icc]; omega
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_coe, hc, K, Nat.mul_comm (r*t), pow_mul, pow_add]
    gcongr; exact Nat.le_pow_clog (by decide) _
  · intro z hz; exact (sum_le_sum (s := univ) (fun j _ ↦ Nat.pow_le_pow_left (hz j) 2)).trans_eq
      (by simp)

end MathlibExt.Probability.Streaming.AMS.Confidence
