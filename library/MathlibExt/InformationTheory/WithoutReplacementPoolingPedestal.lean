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
# Without-replacement pool reads from a flat ticket source

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan defines flat sources as uniform laws on subsets. The pooled
distinct-ticket inverse and pedestal nuisance model are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.WithoutReplacementPoolingPedestal

/-- **Triple-hit report for a pool of three ticket banks.** With total population
$N$ and pooled count $m$, the hit probability is $m(m-1)(m-2)/(N(N-1)(N-2))$.
The register has a common gain and an affine pedestal in the three bank switches.
Normalize the gain by the total denominator before passing it as $s$. The formula
is used at the zero-one switch settings only.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan treats a flat source as uniform on a subset. This
distinct-ticket readout with bank-dependent nuisance offsets is defined here. -/
def report (a b c s f u v w i j k : ℝ) :=
  let m := i*a+j*b+k*c
  f+u*i+v*j+w*k+s*m*(m-1)*(m-2)

private theorem isolate (a b c A B C s S f F u U v V w W : ℝ)
    (p : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < s) (sumpos : 2 < a + b + c)
    (eq : ∀ i ∈ [0, 1], ∀ j ∈ [0, 1], ∀ k ∈ [0, 1],
      report a b c s f u v w i j k = report A B C S F U V W i j k) :
    a=A ∧ b=B ∧ c=C ∧ s=S ∧ f=F ∧ u=U ∧ v=V ∧ w=W := by
  obtain ⟨pa,pb,pc,ps⟩ := p
  have o := eq 0 (by simp) 0 (by simp) 0 (by simp)
  have x := eq 1 (by simp) 0 (by simp) 0 (by simp); have y := eq 0 (by simp) 1 (by simp) 0 (by simp)
  have z := eq 0 (by simp) 0 (by simp) 1 (by simp)
  have xy := eq 1 (by simp) 1 (by simp) 0 (by simp)
  have xz := eq 1 (by simp) 0 (by simp) 1 (by simp)
  have yz := eq 0 (by simp) 1 (by simp) 1 (by simp)
  have xyz := eq 1 (by simp) 1 (by simp) 1 (by simp)
  dsimp only [report] at o x y z xy xz yz xyz
  have t : s*a*b*c=S*A*B*C := by linear_combination (xyz-xy-xz-yz+x+y+z-o)/6
  have d : s*a*b*(a+b-2)=S*A*B*(A+B-2) := by linear_combination (xy-x-y+o)/3
  have e : s*a*c*(a+c-2)=S*A*C*(A+C-2) := by linear_combination (xz-x-z+o)/3
  have g : s*b*c*(b+c-2)=S*B*C*(B+C-2) := by linear_combination (yz-y-z+o)/3
  let n := a+b+c-2; let m := A+B+C-2
  have zz : C*n=c*m := by
    apply mul_left_cancel₀ (mul_pos (mul_pos ps pa) pb).ne'; dsimp only [n,m]
    linear_combination C*d-(A+B-2)*t
  have yy : B*n=b*m := by
    apply mul_left_cancel₀ (mul_pos (mul_pos ps pa) pc).ne'; dsimp only [n,m]
    linear_combination B*e-(A+C-2)*t
  have xx : A*n=a*m := by
    apply mul_left_cancel₀ (mul_pos (mul_pos ps pb) pc).ne'; dsimp only [n,m]
    linear_combination A*g-(B+C-2)*t
  have total : m=n := by dsimp only [m,n] at *; linear_combination -(xx+yy+zz)/2
  rw [total] at xx yy zz; have nn : n≠0 := (sub_pos.mpr sumpos).ne'
  obtain rfl := (mul_right_cancel₀ nn xx).symm; obtain rfl := (mul_right_cancel₀ nn yy).symm
  obtain rfl := (mul_right_cancel₀ nn zz).symm
  have scale := mul_right_cancel₀ pc.ne' t
  obtain rfl := mul_right_cancel₀ pa.ne' (mul_right_cancel₀ pb.ne' scale)
  exact ⟨rfl,rfl,rfl,rfl,by linarith only [o],by linear_combination x-o,
    by linear_combination y-o,by linear_combination z-o⟩

/-- **Three positive banks determine their hidden sizes, physical gain and all offsets.**
The three reference bank sizes are positive integers and their physical gain $g$ is
strictly positive. Observe the empty pool and all seven nonempty pools.
Even the three bank-specific offsets are unknown. Equal reports force equal
counts, physical gain, common floor and each bank offset. With just two banks, at unit
gain and zero offsets, the sizes $(1,2)$ and $(2,2)$ give identical reports for every
pool: each proper pool has fewer than three tickets and the full pool always hits.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.2, flat sources, p. 173. Vadhan discusses uniform finite supports. The inverse from
nonlinear third-order pooled hits with affine nuisance terms is derived here. -/
theorem identify (a b c A B C : ℕ) (pos : 0 < a ∧ 0 < b ∧ 0 < c)
    (g G f F u U v V w W : ℝ) (gain : 0 < g) :
    let den := fun x y z : ℕ ↦ let n : ℝ := x+y+z; n*(n-1)*(n-2)
    ((∀ i∈[0,1],∀ j∈[0,1],∀ k∈[0,1],report a b c (g/den a b c) f u v w i j k=
        report A B C (G/den A B C) F U V W i j k) ↔
      a=A ∧ b=B ∧ c=C ∧ g=G ∧ f=F ∧ u=U ∧ v=V ∧ w=W) ∧
      ∀ i∈([0,1]:List ℝ),∀ j∈([0,1]:List ℝ),
        report 1 2 0 (1/6) 0 0 0 0 i j 0=report 2 2 0 (1/24) 0 0 0 0 i j 0 := by
  intro den
  have sum : 2<(a:ℝ)+b+c := by exact_mod_cast (show 2<a+b+c by omega)
  have sd : 0<den a b c := by
    dsimp only [den]
    exact mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  constructor
  · constructor
    · intro e; obtain ⟨a0,b0,c0,s0,f0,u0,v0,w0⟩ := isolate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ⟨by exact_mod_cast pos.1,by exact_mod_cast pos.2.1,by exact_mod_cast pos.2.2,
          div_pos gain sd⟩ sum e
      have ea : a=A := by exact_mod_cast a0
      have eb : b=B := by exact_mod_cast b0
      have ec : c=C := by exact_mod_cast c0
      subst A; subst B; subst C; exact ⟨rfl,rfl,rfl,(div_left_inj₀ sd.ne').mp s0,f0,u0,v0,w0⟩
    · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ _ _ _ _ _ _; rfl
  · intro i hi j hj; simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> norm_num [report]

end MathlibExt.InformationTheory.WithoutReplacementPoolingPedestal
