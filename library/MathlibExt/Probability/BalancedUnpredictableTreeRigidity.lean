/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Which balanced trees tolerate unpredictable bits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Proposition 6.6, pp. 170–171. Vadhan gives the impossibility bound for extraction from
unpredictable bits. The equality classification for individual trees is established here.
-/

@[expose] public section
namespace MathlibExt.Probability.BalancedUnpredictableTreeRigidity

/-- **A finite prefix rule with a binary output at each terminal node.**
An internal node inspects one more bit and chooses its first or second subtree.
Branches need not have equal depth, and a terminal node inspects no further bits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Proposition 6.6, pp. 170–171. Vadhan studies deterministic output bits computed from a
source with prefix-dependent conditional probabilities. Here the rule may terminate early. -/
inductive Rule where
  | out (b : Bool)
  | fork (l r : Rule)

/-- **Weighted acceptance recursion for an odds bound.** A terminal node gives its output (1 or 0).
At a fork with subtrees $L,R$ the value is the larger of $(L+sR)/(1+s)$ and $(R+sL)/(1+s)$,
computed from the subtree values. At $s=1$ it is the average of the two subtree values.

Read for a source whose next-bit probability after every prefix lies in
$[1/(1+s),s/(1+s)]$, this is the largest acceptance probability of the rule over such sources;
the module defines only the recursion and does not prove this reading.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Proposition 6.6, pp. 170–171. Vadhan imposes two-sided bounds on the bit probabilities at
every prefix. This recursion computes the upper endpoint for an individual rule. -/
noncomputable def peak (s : ℝ) : Rule → ℝ
  | .out b => if b then 1 else 0
  | .fork l r => max (peak s l+s*peak s r) (peak s r+s*peak s l)/(1+s)

/-- **The fair acceptance masses observed at all prefixes of a rule.**
The list includes the root, both subtrees of every internal node, and all terminal
outputs. Multiplicity is immaterial when testing membership of its entries in a set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Proposition 6.6, pp. 170–171. Vadhan allows the next-bit distribution to depend on the
prefix. These masses use fair continuation from each such prefix. -/
noncomputable def levels : Rule → List ℝ
  | .out b => [if b then 1 else 0]
  | .fork l r => peak 1 (.fork l r) :: (levels l ++ levels r)

private noncomputable def join (s x y : ℝ) := max (x+s*y) (y+s*x)/(1+s)
private noncomputable def tilt (s x : ℝ) := s*x/(1+(s-1)*x)

private theorem localEq (s x y : ℝ) (hs : 1 < s) (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) :
    let E := join s (tilt s x) (tilt s y); let G := tilt s ((x+y)/2)
    G≤E ∧ (E=G ↔ x=y ∨ (x=0 ∧ y=1) ∨ (y=0 ∧ x=1)) := by
  have ordered (a b : ℝ) (pa : a∈Set.Icc 0 1) (pb : b∈Set.Icc 0 1) (ab : a≤b) :
      let e := join s (tilt s a) (tilt s b); let g := tilt s ((a+b)/2)
      g≤e ∧ (e=g ↔ a=b ∨ (a=0 ∧ b=1)) := by
    intro e g; let A := 1+(s-1)*a; let B := 1+(s-1)*b
    have pA : 0<A := by dsimp [A]; nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) pa.1]
    have pB : 0<B := by dsimp [B]; nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) pb.1]
    have idA : tilt s a*A=s*a := div_mul_cancel₀ _ pA.ne'
    have idB : tilt s b*B=s*b := div_mul_cancel₀ _ pB.ne'
    have dif : (tilt s b-tilt s a)*(A*B)=s*(b-a) := by
      dsimp only [A,B] at *; linear_combination (1+(s-1)*a)*idB-(1+(s-1)*b)*idA
    have ps : 0<s := by linarith
    have ord : tilt s a≤tilt s b := by
      apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left _ (mul_pos pA pB)
      rw [dif]; exact mul_nonneg ps.le (sub_nonneg.mpr ab)
    have imp : tilt s a=tilt s b ↔ a=b := by
      constructor
      · intro z; rw [z,sub_self,zero_mul] at dif; rcases mul_eq_zero.mp dif.symm with bad|bad
        · exact (ps.ne' bad).elim
        · linarith only [bad]
      · rintro rfl; rfl
    have ej : e*(1+s)=tilt s a+s*tilt s b := by
      dsimp only [e,join]; rw [div_mul_cancel₀ _ (by linarith),max_eq_left]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ord)]
    have gj : g*(A+B)=tilt s a*A+tilt s b*B := by
      rw [idA,idB]
      let c := 1+(s-1)*((a+b)/2)
      have two : A+B=2*c := by dsimp [A,B,c]; ring
      have pc : 0<c := by linarith only [two,pA,pB]
      have rem : g*c=s*((a+b)/2) := div_mul_cancel₀ _ pc.ne'
      rw [two]; linear_combination 2*rem
    have gap : (e-g)*((1+s)*(A+B))=(s*A-B)*(tilt s b-tilt s a) := by
      linear_combination (A+B)*ej-(1+s)*gj
    have pos := mul_pos (show 0<1+s by linarith) (add_pos pA pB)
    have form : s*A-B=(s-1)*((1-b)+s*a) := by dsimp [A,B]; ring
    have zz : 0≤(1-b)+s*a := add_nonneg (sub_nonneg.mpr pb.2) (mul_nonneg ps.le pa.1)
    have bound := mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.le) zz) (sub_nonneg.mpr ord)
    rw [form] at gap; refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (gap.symm ▸ bound) pos),?_⟩
    constructor
    · intro eq; rw [eq,sub_self,zero_mul] at gap; rcases mul_eq_zero.mp gap.symm with z|z
      · right; have f := (mul_eq_zero.mp z).resolve_left (sub_pos.mpr hs).ne'
        have sa := mul_nonneg ps.le pa.1; have t : s*a=0 := by linarith only [f,sa,pb.2]
        exact ⟨(mul_eq_zero.mp t).resolve_left ps.ne',by linarith only [f,t]⟩
      · exact .inl (imp.mp (by linarith only [z]))
    · rintro (eq|⟨u,v⟩)
      · have h := imp.mpr eq; rw [h,sub_self,mul_zero] at gap
        exact sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_right pos.ne')
      · have z : (1-b)+s*a=0 := by rw [u,v]; ring
        rw [z,mul_zero,zero_mul] at gap
        exact sub_eq_zero.mp ((mul_eq_zero.mp gap).resolve_right pos.ne')
  intro E G; rcases le_total x y with h|h
  · have z := ordered x y hx hy h; exact ⟨z.1,z.2.trans (by grind [hx.1,hy.2])⟩
  · have z := ordered y x hy hx h
    have J : E=join s (tilt s y) (tilt s x) := by dsimp [E,join]; rw [max_comm]
    rw [J,show G=tilt s ((y+x)/2) by dsimp [G]; rw [add_comm x y]]
    exact ⟨z.1,z.2.trans (by grind [hx.2,hy.1])⟩

/-- **An unbiased tree attains the single-bit ceiling exactly when no prefix is partly biased.**
Take a finite rule accepting with probability one half under fair bits and a conditional
odds bound $s$ strictly larger than one, so that `peak 1 T = 1/2`. Then `peak s T` equals
$s/(1+s)$ exactly when every entry of `levels T` is zero, one half, or one. Otherwise
`peak s T` is strictly larger. Reading `peak s` as the largest acceptance under prefix-dependent
biases is not proved here (see `peak`). Terminal
outputs and redundant branches are both allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
*Foundations and Trends in Theoretical Computer Science*, Vol. 7, Nos. 1–3 (2011),
§6.1.1, Proposition 6.6, pp. 170–171. Vadhan states that no deterministic bit rule beats the
single-bit worst-case error, leaving the proof as Problem 6.6. The assertion here characterizes
individual balanced rules at equality. -/
theorem rigid (s : ℝ) (hs : 1 < s) (T : Rule) (balanced : peak 1 T = 1 / 2) :
    (peak s T=s/(1+s) ↔ ∀ x∈levels T,x=0 ∨ x=1/2 ∨ x=1) ∧
    ((∃ x∈levels T,x≠0 ∧ x≠1/2 ∧ x≠1) → s/(1+s)<peak s T) := by
  let good := fun x : ℝ ↦ x=0 ∨ x=1/2 ∨ x=1
  have fair (L R : Rule) : peak 1 (.fork L R)=(peak 1 L+peak 1 R)/2 := by norm_num [peak,add_comm]
  have root (t : Rule) : peak 1 t∈levels t := by cases t <;> simp [levels,peak]
  have all (t : Rule) : peak 1 t∈Set.Icc 0 1 ∧ tilt s (peak 1 t)≤peak s t ∧
      (peak s t=tilt s (peak 1 t) ↔ ∀ x∈levels t,good x) := by
    induction t with
    | out b =>
      have one : tilt s 1=1 := by
        dsimp [tilt]
        rw [show 1+(s-1)*1=s by ring,mul_one]
        exact div_self (show s≠0 by linarith)
      cases b <;> norm_num [levels,peak,good,one,show tilt s 0=0 by simp [tilt]]
    | fork l r il ir =>
      let x:=peak 1 l; let y:=peak 1 r; let X:=tilt s x; let Y:=tilt s y
      let A:=peak s l; let B:=peak s r
      have L : X≤A := il.2.1; have R : Y≤B := ir.2.1
      have cmp (a b A B : ℝ) (l : a≤A) (r : b≤B) :
          join s a b≤join s A B ∧ (join s a b=join s A B ↔ a=A ∧ b=B) := by
        have pp : 0<1+s := by linarith
        have u := mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr l)
        have v := mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr r)
        dsimp only [join]; rw [div_le_div_iff_of_pos_right pp,div_left_inj₀ pp.ne']
        constructor
        · apply max_le
          · exact (show a+s*b≤A+s*B by linarith).trans (le_max_left ..)
          · exact (show b+s*a≤B+s*A by linarith).trans (le_max_right ..)
        · constructor
          · intro eq; rcases le_total (a+s*b) (b+s*a) with h|h
            · rw [max_eq_right h] at eq
              have z := le_max_right (A+s*B) (B+s*A)
              constructor <;> linarith
            · rw [max_eq_left h] at eq
              have z := le_max_left (A+s*B) (B+s*A)
              constructor <;> linarith
          · rintro ⟨rfl,rfl⟩; rfl
      have loc := localEq s x y hs il.1 ir.1; have up := cmp X Y A B L R
      rw [fair]; change ((x+y)/2∈Set.Icc 0 1) ∧ _
      refine ⟨⟨by linarith only [il.1.1,ir.1.1],by linarith only [il.1.2,ir.1.2]⟩,loc.1.trans
          up.1,?_⟩
      change join s A B=tilt s ((x+y)/2) ↔ _
      constructor
      · intro eq
        have e := up.2.mp (le_antisymm up.1 (by rw [eq]; exact loc.1))
        have ll := il.2.2.mp e.1.symm; have rr := ir.2.2.mp e.2.symm
        have shape := loc.2.mp (by change join s X Y=_; rw [e.1,e.2]; exact eq)
        have gx := ll _ (root l); have gy := rr _ (root r)
        have mid : good ((x+y)/2) := by
          dsimp [good] at gx gy ⊢
          change x=0 ∨ x=1/2 ∨ x=1 at gx
          rcases shape with t|⟨p,q⟩|⟨p,q⟩ <;> grind
        simp only [levels,List.mem_cons,List.mem_append, fair]; grind
      · intro H; have left : ∀ z∈levels l,good z := fun z hz ↦ H z (by simp [levels,hz])
        have right : ∀ z∈levels r,good z := fun z hz ↦ H z (by simp [levels,hz])
        have gx := left _ (root l)
        have gy := right _ (root r)
        have gm := H _ (root (.fork l r))
        rw [fair] at gm
        change good x at gx; change good y at gy; change good ((x+y)/2) at gm
        have cond : x=y ∨ x=0 ∧ y=1 ∨ y=0 ∧ x=1 := by dsimp [good] at *; grind
        have z := loc.2.mpr cond
        dsimp only [A,B]; rw [il.2.2.mpr left,ir.2.2.mpr right]; exact z
  have t := all T; rw [balanced] at t
  have half : tilt s (1/2)=s/(1+s) := by dsimp [tilt]; field_simp; ring
  rw [half] at t; refine ⟨t.2.2,?_⟩; rintro ⟨x,hx,a,b,c⟩; apply lt_of_le_of_ne t.2.1
  intro z; exact (t.2.2.mp z.symm x hx).elim a (fun h ↦ h.elim b c)

end MathlibExt.Probability.BalancedUnpredictableTreeRigidity
