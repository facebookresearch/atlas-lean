/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.InfiniteWord.WordFactorComplexity
public import MathlibExt.NumberTheory.MallowsTree
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.MeasureTheory.Measure.Lebesgue.IntervalDensity

/-!
# Factor complexity of Mallows representations

For Lebesgue-almost every irrational $\alpha \in (0, 1)$, the Mallows representation of
$\alpha$ has exactly $3^n$ distinct factors of length $n$ for every $n \ge 0$.
See `mallowsRep_ae_factorComplexity`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Letter chosen at a Mallows-tree vertex.** Let a vertex of the Mallows tree have gap
$(a, b)$ and label $\langle p, q \rangle$, the pair of fractions that Mallows' insertion rule
inserts between $a$ and $b$. For a real number $\alpha$, the letter chosen at this vertex is $L$
if $\alpha < p$; otherwise it is $M$ if $\alpha < q$, and $R$ if $\alpha \ge q$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 4. -/
noncomputable def mallowsChoose (α : ℝ) (I : (ℕ × ℕ) × (ℕ × ℕ)) : MallowsLetter :=
  if α < natPairToReal (mallowsInsert I.1 I.2).1 then .L
  else if α < natPairToReal (mallowsInsert I.1 I.2).2 then .M else .R

/-- **Gaps along the Mallows path of a real number.** Fractions $n/m$ are written as pairs
$(n, m)$ of natural numbers. For a gap $(a, b)$ let $\langle p, q\rangle$ be the pair that
Mallows' insertion rule inserts in $(a, b)$. For a real number $\alpha$, the gaps
$I_0, I_1, \dots$ are defined by $I_0 = (0/1, 1/1)$ and, if $I_i = (a, b)$, by
$I_{i+1} = (a, p)$ when $\alpha < p$, $I_{i+1} = (p, q)$ when $p \le \alpha < q$, and
$I_{i+1} = (q, b)$ when $\alpha \ge q$. In the paper's notation, $I_i$ is the gap of the vertex
$\mathrm{pf}_{i+1}(\alpha)$ of the Mallows tree visited at step $i + 1$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 4. -/
noncomputable def mallowsInterval (α : ℝ) : ℕ → (ℕ × ℕ) × (ℕ × ℕ)
  | 0 => ((0, 1), (1, 1))
  | i + 1 => mallowsChild (mallowsInterval α i) (mallowsChoose α (mallowsInterval α i))

/-- **Mallows representation.** For a real number $\alpha$, the Mallows representation
$M(\alpha) = M_1(\alpha) M_2(\alpha) \cdots$ is the infinite word over $\{L, M, R\}$ that records
the path of $\alpha$ down the Mallows tree. Fractions are written as numerator–denominator pairs.
Start with the gap between $0/1$ and $1/1$. At step $i \ge 1$, if the current gap lies between
$a = n_1/m_1$ and $b = n_2/m_2$, let $(p, q)$ be the pair that Mallows' rule inserts into it:
$p = (n_1 + n_2)/(m_1 + m_2)$ and $q = (n_1 + 2n_2)/(m_1 + 2m_2)$ if $n_1$ is even, and
$p = (2n_1 + n_2)/(2m_1 + m_2)$ and $q = (n_1 + n_2)/(m_1 + m_2)$ if $n_1$ is odd. Then
$M_i(\alpha) = L$ and the next gap is $(a, p)$ if $\alpha < p$; $M_i(\alpha) = M$ and the next
gap is $(p, q)$ if $p \le \alpha < q$; and $M_i(\alpha) = R$ and the next gap is $(q, b)$
otherwise.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Definition 4. -/
noncomputable def mallowsRep (α : ℝ) (i : ℕ) : MallowsLetter :=
  mallowsChoose α (mallowsInterval α i)

end

open Set Filter MeasureTheory
open scoped Topology

namespace MallowsGap

local notation "Gap" => (ℕ × ℕ) × (ℕ × ℕ)

private noncomputable def inside (g : Gap) : Set ℝ := Ioo (natPairToReal g.1) (natPairToReal g.2)

private noncomputable def width (g : Gap) : ℝ := natPairToReal g.2 - natPairToReal g.1

private structure Valid (g : Gap) : Prop where
  left : 0 < g.1.2
  right : 0 < g.2.2
  det : g.2.1 * g.1.2 = g.1.1 * g.2.2 + 1

variable {g : Gap} {x : ℝ}

private lemma Valid.child (h : Valid g) (c : MallowsLetter) : Valid (mallowsChild g c) := by
  obtain ⟨ha, hb, hd⟩ := h
  cases c <;> by_cases hp : g.1.1 % 2 = 0 <;>
    simp only [mallowsChild, mallowsInsert, hp, ↓reduceIte] <;>
    constructor <;> first | omega | nlinarith only [hd]

private lemma Valid.width_eq (h : Valid g) : width g = 1 / (↑g.1.2 * ↑g.2.2 : ℝ) := by
  have ha : (0 : ℝ) < g.1.2 := by exact_mod_cast h.left
  have hb : (0 : ℝ) < g.2.2 := by exact_mod_cast h.right
  have hd : (g.2.1 : ℝ) * g.1.2 = (g.1.1 : ℝ) * g.2.2 + 1 := by exact_mod_cast h.det
  unfold width natPairToReal
  field_simp
  linarith

private lemma Valid.lt (h : Valid g) : natPairToReal g.1 < natPairToReal g.2 := by
  apply sub_pos.mp
  change 0 < width g
  rw [h.width_eq]
  have := h.left
  have := h.right
  positivity

private lemma Valid.child_mem (h : Valid g) (c : MallowsLetter)
    (hx : x ∈ inside (mallowsChild g c)) : x ∈ inside g ∧ mallowsChoose x g = c := by
  have hl := (h.child .L).lt
  have hm := (h.child .M).lt
  have hr := (h.child .R).lt
  cases c <;> simp only [inside, mem_Ioo, mallowsChild] at hx hl hm hr ⊢
  · exact ⟨⟨hx.1, hx.2.trans (hm.trans hr)⟩, by simp [mallowsChoose, hx.2]⟩
  · exact ⟨⟨hl.trans hx.1, hx.2.trans hr⟩, by simp [mallowsChoose, hx.1.not_gt, hx.2]⟩
  · exact ⟨⟨(hl.trans hm).trans hx.1, hx.2⟩, by
      simp [mallowsChoose, (hm.trans hx.1).not_gt, hx.1.not_gt]⟩

private lemma path_valid (x : ℝ) (i : ℕ) : Valid (mallowsInterval x i) := by
  induction i with
  | zero => exact ⟨Nat.one_pos, Nat.one_pos, rfl⟩
  | succ i ih => exact ih.child _

private lemma path_mem (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) (i : ℕ) :
    x ∈ inside (mallowsInterval x i) := by
  have hne (p : ℕ × ℕ) : x ≠ natPairToReal p := by
    simpa [natPairToReal] using hi.ne_rational p.1 p.2
  induction i with
  | zero => simpa [inside, mallowsInterval, natPairToReal] using hx
  | succ i ih =>
    rw [mallowsInterval, mallowsChoose]
    split_ifs with hp hq
    · exact ⟨ih.1, hp⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt hp) (hne _).symm, hq⟩
    · exact ⟨lt_of_le_of_ne (le_of_not_gt hq) (hne _).symm, ih.2⟩

private lemma path_eq (x : ℝ) (i : ℕ) {y : ℝ} (hy : y ∈ inside (mallowsInterval x i)) :
    mallowsInterval y i = mallowsInterval x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [mallowsInterval] at hy
    obtain ⟨hmem, heq⟩ := (path_valid x i).child_mem _ hy
    rw [mallowsInterval, mallowsInterval, ih hmem, heq]

private def height (g : Gap) : ℕ := g.1.2 + g.2.2

private lemma Valid.height_child (h : Valid g) (c : MallowsLetter) :
    height g < height (mallowsChild g c) ∧ height (mallowsChild g c) ≤ 3 * height g := by
  obtain ⟨ha, hb, _⟩ := h
  cases c <;> by_cases hp : g.1.1 % 2 = 0 <;>
    simp only [height, mallowsChild, mallowsInsert, hp, ↓reduceIte] <;> omega

private lemma path_shrinks (x : ℝ) :
    Tendsto (fun i => width (mallowsInterval x i)) atTop (𝓝[>] 0) := by
  have h (i : ℕ) : i + 2 ≤ height (mallowsInterval x i) := by
    induction i with
    | zero => exact le_rfl
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt ((path_valid x i).height_child _).1)
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_, .of_forall fun i => sub_pos.mpr (path_valid x i).lt⟩
  simp_rw [fun i => (path_valid x i).width_eq, one_div]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono ?_ tendsto_natCast_atTop_atTop)
  intro i
  have hh := h i
  unfold height at hh
  have ha := (path_valid x i).left
  have hb := (path_valid x i).right
  norm_cast
  nlinarith

private def Balanced (g : Gap) : Prop := height g ≤ 4 * g.1.2 ∧ height g ≤ 4 * g.2.2

-- A child with very different denominators retains the parent's smaller-denominator endpoint.
private def anchor (g : Gap) : ℕ × ℕ := if g.1.2 ≤ g.2.2 then g.1 else g.2

private lemma anchor_child (c : MallowsLetter) (hb : ¬ Balanced (mallowsChild g c)) :
    anchor (mallowsChild g c) = anchor g := by
  cases c <;> by_cases hp : g.1.1 % 2 = 0 <;>
    simp only [Balanced, height, anchor, mallowsChild, mallowsInsert, hp, ↓reduceIte] at hb ⊢ <;>
    split_ifs <;> first | rfl | omega

private lemma often_balanced (hx : x ∈ Ioo (0 : ℝ) 1) (hi : Irrational x) :
    ∃ᶠ i in atTop, Balanced (mallowsInterval x i) := by
  by_contra h
  obtain ⟨k, hk⟩ := eventually_atTop.1 (not_frequently.mp h)
  let a := anchor (mallowsInterval x k)
  have he (i : ℕ) (hi : k ≤ i) : anchor (mallowsInterval x i) = a := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hil ih => exact (anchor_child _ (hk _ (by omega : k ≤ i + 1))).trans ih
  have ha : 0 < |x - natPairToReal a| := by
    apply abs_pos.mpr
    apply sub_ne_zero.mpr
    simpa [natPairToReal] using hi.ne_rational a.1 a.2
  obtain ⟨i, hik, ht⟩ := ((eventually_ge_atTop k).and
    ((path_shrinks x).eventually (nhdsWithin_le_nhds (eventually_lt_nhds ha)))).exists
  rw [← he i hik] at ht
  obtain ⟨hl, hr⟩ := path_mem hx hi i
  unfold width anchor at ht
  rw [lt_abs] at ht
  split at ht <;> rcases ht with ht | ht <;> linarith

-- The open gap at the end of a prescribed block is a cylinder for that block.
private lemma descendant (h : Valid g) {n : ℕ} (w : Fin n → MallowsLetter) :
    ∃ d : Gap, Valid d ∧ height d ≤ 3 ^ n * height g ∧
      ∀ y ∈ inside d, y ∈ inside g ∧ ∀ i, mallowsInterval y i = g →
        InfiniteWord.factor (mallowsRep y) n i = w := by
  induction n generalizing g with
  | zero =>
    exact ⟨g, h, by simp, fun _ hy => ⟨hy, fun _ _ => funext fun j => Fin.elim0 j⟩⟩
  | succ n ih =>
    obtain ⟨d, hd, hh, hw⟩ := ih (h.child (w 0)) (fun j => w j.succ)
    refine ⟨d, hd, hh.trans ?_, ?_⟩
    · rw [pow_succ, mul_assoc]
      exact Nat.mul_le_mul_left _ (h.height_child _).2
    intro y hy
    obtain ⟨hyc, htail⟩ := hw y hy
    obtain ⟨hyg, hc⟩ := h.child_mem _ hyc
    refine ⟨hyg, fun i he => ?_⟩
    have he' : mallowsInterval y (i + 1) = mallowsChild g (w 0) := by
      rw [mallowsInterval, he, hc]
    funext j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa [mallowsRep, he] using hc
    · change mallowsRep y (i + (k.val + 1)) = w k.succ
      rw [show i + (k.val + 1) = i + 1 + k.val by omega]
      exact congrFun (htail _ he') k

private lemma width_bound {d : Gap} {n : ℕ} (h : Valid g) (hb : Balanced g) (hd : Valid d)
    (hh : height d ≤ 3 ^ n * height g) :
    width g / ((3 : ℝ) ^ n * 4) ^ 2 ≤ width d := by
  have hle : d.1.2 * d.2.2 ≤ (g.1.2 * g.2.2) * (3 ^ n * 4) ^ 2 := by
    calc
      _ ≤ height d * height d := Nat.mul_le_mul (Nat.le_add_right _ _) (Nat.le_add_left _ _)
      _ ≤ (3 ^ n * (4 * g.1.2)) * (3 ^ n * (4 * g.2.2)) :=
        Nat.mul_le_mul (hh.trans (Nat.mul_le_mul_left _ hb.1))
          (hh.trans (Nat.mul_le_mul_left _ hb.2))
      _ = _ := by ring
  rw [h.width_eq, hd.width_eq, div_div]
  have := hd.left
  have := hd.right
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hle)

-- Take the interior so that the density theorem applies without a measurability proof
-- for the coding map. Every open cylinder found above lies in this interior.
private lemma ae_factor {n : ℕ} (w : Fin n → MallowsLetter) :
    ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), Irrational x →
      w ∈ InfiniteWord.factorSet (mallowsRep x) n := by
  let U := interior {y | w ∈ InfiniteWord.factorSet (mallowsRep y) n}
  have hU : IsOpen U := isOpen_interior
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae (Real.ae_hasIntervalDensity_indicator hU.measurableSet.nullMeasurableSet)]
    with x hx hden hi
  change x ∈ {y | w ∈ InfiniteWord.factorSet (mallowsRep y) n}
  apply interior_subset (s := {y | w ∈ InfiniteWord.factorSet (mallowsRep y) n})
  change x ∈ U
  by_contra hnot
  rw [indicator_of_notMem hnot] at hden
  let C := ((3 : ℝ) ^ n * 4) ^ 2
  have hc : 0 < C := by unfold C; positivity
  have small := (hden.comp (path_shrinks x)).eventually
    (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / (2 * C)))
  obtain ⟨i, hb, hs⟩ := ((often_balanced hx hi).and_eventually small).exists
  let g := mallowsInterval x i
  let J := Ioo (x - width g) (x + width g)
  change volume.real (U ∩ J) / (2 * width g) < 1 / (2 * C) at hs
  have hg : Valid g := path_valid x i
  have hp : 0 < width g := sub_pos.mpr hg.lt
  obtain ⟨d, hd, hh, hw⟩ := descendant hg w
  have hsub : inside d ⊆ U := by
    apply interior_maximal _ isOpen_Ioo
    intro y hy
    obtain ⟨hyg, he⟩ := hw y hy
    exact ⟨i, he i (path_eq x i hyg)⟩
  have hJ : inside d ⊆ J := by
    intro y hy
    have hy' : y ∈ inside g := (hw y hy).1
    have hx' : x ∈ inside g := path_mem hx hi i
    change x - width g < y ∧ y < x + width g
    unfold width
    constructor <;> linarith [hy'.1, hy'.2, hx'.1, hx'.2]
  have hlow : width g / C ≤ volume.real (U ∩ J) := by
    apply (width_bound hg hb hd hh).trans
    rw [show width d = volume.real (inside d) from (Real.volume_real_Ioo_of_le hd.lt.le).symm]
    exact measureReal_mono (subset_inter hsub hJ) (measure_ne_top_of_subset inter_subset_right
      (by unfold J; simp))
  apply hs.not_ge
  rw [le_div_iff₀ (by positivity)]
  convert hlow using 1
  field_simp

end MallowsGap

/-- **Factor complexity of almost every Mallows representation.** For almost every irrational
$\alpha \in (0, 1)$, with respect to Lebesgue measure, the factor complexity of the Mallows
representation $M(\alpha)$ satisfies $p_{M(\alpha)}(n) = 3^n$ for every $n \ge 0$.

Source: Takanori Hida, *The Mallows Representation of the Irrational Numbers*, INTEGERS 25
(2025), Article A78, Corollary 5 (`integers-2025-A78-cor-5`). -/
public theorem mallowsRep_ae_factorComplexity :
    ∀ᵐ α ∂(MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)), Irrational α →
      ∀ n, wordFactorComplexity (mallowsRep α) n = 3 ^ n := by
  have h : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), ∀ n (w : Fin n → MallowsLetter),
      Irrational x → w ∈ InfiniteWord.factorSet (mallowsRep x) n :=
    ae_all_iff.mpr fun _ => ae_all_iff.mpr MallowsGap.ae_factor
  filter_upwards [h] with x hx hi n
  have he : InfiniteWord.factorSet (mallowsRep x) n = univ :=
    eq_univ_of_forall fun w => hx n w hi
  rw [wordFactorComplexity, he, ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, show Fintype.card MallowsLetter = 3 by decide]

end MetaMathlibExt
