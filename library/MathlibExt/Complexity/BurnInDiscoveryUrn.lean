/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability

/-- **Three discovery readings and repeat odds recover an urn's hidden alphabet and burn-in.**
Each of $K$ labels starts with mass $a>0$. Draw proportionally to mass and add one
to the drawn label. Condition on all-distinct histories of lengths $n,n+1,n+2$, with
$n$ unreported and $n+2<K$. Report a new label with conditional probability $d$, $0<d\le 1$,
the same for each history and new label, and never report an old one as new. Record the resulting
exact probabilities. The algebraic identity holds for all $d>0$ as a scaling factor.
A further history contains a doubleton and a singleton;
read the ratio of their predictive probabilities. These four numbers determine the
alphabet size, initial history length, pseudo-count and reporting efficiency.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 8.31(a), p. 239, asks about a Bernoulli panel with a uniformly
mixed bias. The hidden alphabet and history-size inverse for a symmetric reinforced urn is
proved here. -/
theorem burn_in_discovery_urn (K n : ℕ) (room : n + 2 < K) (a d : ℝ) (pa : 0 < a) (pd : 0 < d) :
    let Y := fun (k n : ℕ) (a d : ℝ) (j : ℕ) =>
      d*((k:ℝ)-((n:ℝ)+j))*a/((k:ℝ)*a+n+j)
    let y := Y K n a d; let r := (a+2)/(a+1); let A := (2-r)/(r-1)
    let q := (y 0-y 1)/(y 1-y 2); let T := 2/(q-1)
    let C := T*y 0-(T+1)*y 1; let L := T*y 0/C; let k := (T+L)/(A+1)
    A=a ∧ k=K ∧ k-L=n ∧ C/A=d := by
  intro Y y r A q T C L k
  let t := (K:ℝ)*a+n; let l := (K:ℝ)-n; let c := d*a
  have pk : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have pt : 0<t := by dsimp [t]; positivity
  have pl : 0<l := by dsimp only [l]; exact sub_pos.mpr (by exact_mod_cast (show n<K by omega))
  have pc : 0<c := mul_pos pd pa
  have val j : y j=c*(l-j)/(t+j) := by dsimp only [y,Y,c,l,t]; congr 1; ring
  have diff j : y j-y (j+1)=c*(t+l)/((t+j)*(t+j+1)) := by
    rw [val,val]; push_cast; field_simp; ring
  have qv : q=(t+2)/t := by
    change (y 0-y (0+1))/(y 1-y (1+1))=_; rw [diff,diff]; push_cast
    have sum := add_pos pt pl; field_simp; ring
  have av : A=a := by dsimp [A,r]; field_simp; ring
  have tv : T=t := by dsimp only [T]; rw [qv]; field_simp; ring
  have cv : C=c := by dsimp only [C]; rw [tv,val,val]; push_cast; field_simp; ring
  have lv : L=l := by dsimp only [L]; rw [tv,val,cv]; push_cast; field_simp; ring
  have kv : k=K := by dsimp only [k]; rw [tv,lv,av]; dsimp only [t,l]; field_simp; ring
  rw [av,kv,lv,cv]; exact ⟨rfl,rfl,by dsimp only [l]; ring,by dsimp only [c]; field_simp⟩

end MathlibExt.Probability
