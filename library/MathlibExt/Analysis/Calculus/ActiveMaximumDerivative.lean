/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Fintype.Lattice
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.Linarith

/-!
# First-order approximations for functions between bounds and for finite maxima

A function squeezed between two functions with a common first-order approximation inherits it.
For a nonempty finite family of real-valued functions, all differentiable at $p$, let $M$ be their
pointwise maximum. The first-order approximation to $M$ at $p$ uses only the functions attaining
$M(p)$. Taking the pointwise maximum of those derivatives gives a model that need not be linear.
-/

public section

open Filter Set Asymptotics
open scoped Topology

namespace ActiveMaximumDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Differentiation between two touching bounds.**
Let $f,g,h$ be real-valued functions on a real normed space and $S$ any subset. If all three
agree at $p$, if $f\le g\le h$ near $p$ within $S$, and if $f,h$ have the same Fréchet
derivative $L$ at $p$ within $S$, then $g$ also has derivative $L$ there. No continuity of
$g$ away from $p$ is assumed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.14, p. 45, poses the squeeze problem on an open subset of Euclidean space. The relative
version for arbitrary subsets of real normed spaces is derived here. -/
theorem derivative_between {f g h : E → ℝ} {S : Set E} {p : E} {L : E →L[ℝ] ℝ}
    (hf : HasFDerivWithinAt f L S p) (hh : HasFDerivWithinAt h L S p)
    (hfg : f p = g p) (hhg : h p = g p) (hb : ∀ᶠ x in 𝓝[S] p, f x ≤ g x ∧ g x ≤ h x) :
    HasFDerivWithinAt g L S p := by
  rw [hasFDerivWithinAt_iff_isLittleO, isLittleO_iff]; intro ε hε
  filter_upwards [hf.isLittleO.bound hε, hh.isLittleO.bound hε, hb] with x hx hy hz
  simp only [Real.norm_eq_abs, abs_le, hfg, hhg] at hx hy ⊢
  constructor <;> linarith [hz.1, hz.2, hx.1, hy.2]

variable {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → E → ℝ} {L : ι → E →L[ℝ] ℝ} {p : E}

local notation "env" => (fun (g : ι → E → ℝ) (x : E) =>
  Finset.univ.sup' Finset.univ_nonempty (fun i => g i x))

/-- **First-order approximation of a finite maximum at a tie.**
Let $M=\max_i f_i$ for a nonempty finite family of real-valued functions differentiable at $p$
in a real normed space. If $L_i$ is the derivative of $f_i$ there, then
$M(x)=M(p)+H(x-p)+o(\|x-p\|)$, where $H(v)$ is the largest $L_i(v)$ among precisely the
indices with $f_i(p)=M(p)$. This approximation holds as $x$ approaches $p$ from any direction.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.14, p. 45, asks about touching bounds with the same derivative. The finite-maximum
approximation with possibly different active derivatives is derived here. -/
theorem maximum_expansion (hd : ∀ i, HasFDerivAt (f i) (L i) p) :
    ∃ H : E → ℝ, (∀ v, IsGreatest ((fun i => L i v) '' {i | f i p = env f p}) (H v)) ∧
      (fun x => env f x - env f p - H (x - p)) =o[𝓝 p] (fun x => x - p) := by
  classical
  let A := Finset.univ.filter (fun i => f i p = env f p)
  have memA (i : ι) : i ∈ A ↔ f i p = env f p := by simp [A]
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => f i p)
  have hA : A.Nonempty := ⟨j, (memA j).mpr hj.symm⟩
  let H (v : E) := A.sup' hA (fun i => L i v)
  have Hmax (v : E) : IsGreatest ((fun i => L i v) '' {i | f i p = env f p}) (H v) := by
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup' hA (fun i => L i v)
    exact ⟨⟨i, (memA i).mp hi, he.symm⟩, fun _ ⟨i, hi, he⟩ =>
      he ▸ Finset.le_sup' (fun i => L i v) ((memA i).mpr hi)⟩
  have active : ∀ᶠ x in 𝓝 p, ∀ i, f i x = env f x → i ∈ A := by
    apply eventually_all.mpr; intro i; by_cases hi : i ∈ A
    · exact .of_forall fun _ _ => hi
    have hlt : f i p < env f p := lt_of_le_of_ne
      (Finset.le_sup' (fun j => f j p) (Finset.mem_univ i)) (fun he => hi ((memA i).mpr he))
    have hn := (hd i).continuousAt.tendsto.eventually_lt (hd j).continuousAt.tendsto
      (hlt.trans_eq hj)
    filter_upwards [hn] with x hx he
    exact False.elim ((hx.trans_le (Finset.le_sup' (fun k => f k x) (Finset.mem_univ j))).ne he)
  refine ⟨H, Hmax, isLittleO_iff.mpr (fun {ε} hε => ?_)⟩
  have allE := eventually_all.mpr (fun i => (hd i).isLittleO.bound hε)
  filter_upwards [active, allE] with x hx he
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => f i x)
  obtain ⟨k, hk, hkv⟩ := Finset.exists_mem_eq_sup' hA (fun k => L k (x - p))
  have hiA := hx i hi.symm
  have low := he k; have high := he i
  simp only [Real.norm_eq_abs, abs_le] at low high ⊢
  rw [(memA k).mp hk] at low
  rw [(memA i).mp hiA] at high
  change H (x - p) = L k (x - p) at hkv
  change env f x = f i x at hi
  constructor
  · linarith only [low.1, hkv, Finset.le_sup' (fun k => f k x) (Finset.mem_univ k)]
  · have hv : L i (x - p) ≤ H (x - p) := Finset.le_sup' (fun j => L j (x - p)) hiA
    linarith only [high.2, hi, hv]

/-- **A finite maximum is differentiable exactly when its active derivatives agree.**
For real-valued functions $f_i$ differentiable at $p$ in a real normed space, with nonempty
finite index set, $M=\max_i f_i$ has Fréchet derivative $D$ at $p$ if and only if every
$f_i$ attaining the maximum there has derivative $D$. Strictly smaller branches impose no
condition on the value of $D$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.3, Exercise
8.3.14, p. 45. The exercise treats a single function between two touching bounds with one
derivative; the necessity and sufficiency criterion for a finite maximum is derived here. -/
theorem maximum_hasFDerivAt_iff (hd : ∀ i, HasFDerivAt (f i) (L i) p) (D : E →L[ℝ] ℝ) :
    HasFDerivAt (env f) D p ↔ ∀ i, f i p = env f p → L i = D := by
  constructor
  · intro hD i hi
    have hm : IsLocalMin (env f - f i) p := .of_forall fun x => by
      simp only [Pi.sub_apply, ← hi, sub_self, sub_nonneg]
      exact Finset.le_sup' (fun j => f j x) (Finset.mem_univ i)
    exact (sub_eq_zero.mp (hm.hasFDerivAt_eq_zero (hD.sub (hd i)))).symm
  · intro hD
    obtain ⟨H, hm, he⟩ := maximum_expansion hd
    have eq (v) : H v = D v := by
      obtain ⟨i, hi, hv⟩ := (hm v).1
      exact hv.symm.trans (congrArg (fun K : E →L[ℝ] ℝ => K v) (hD i hi))
    simpa only [hasFDerivAt_iff_isLittleO, eq] using he

end ActiveMaximumDerivative
