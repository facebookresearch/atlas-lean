/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCofinalComparison
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.OfSequence
meta import Mathlib.Tactic.Ring
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero integer Roos class under the actual even cofinal comparison

The original tower has integer carriers and successor multiplication by two.
Its alternating defect is not a boundary. The original finite-defect map sends
it to the constant-one defect of the selected multiplication-by-four tower.
The actual cokernel Iso, rather than a stipulated quotient chart, transports
the nonzero class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Limits.SequentialSubsequence

namespace CofinalIntegerCokernel

/-- **Original integer coefficient object.**
Let $Z$ be the native object of integer modules whose carrier is $\mathbb Z$.

Source: derived here.
-/
def Z : ModuleCat.{0} ℤ := ModuleCat.of ℤ ℤ

/-- **Original doubling endomorphism.**
On $Z$, the morphism $t=2\cdot1_Z$ is the original multiplication-by-two map.

Source: derived here.
-/
def twice : Z ⟶ Z := (2 : ℕ) • 𝟙 Z

private theorem twice_apply (x : ℤ) : twice.hom x = 2 * x := by
  simp [twice, two_nsmul, two_mul]

/-- **The actual inverse integer sequence.**
The native inverse-sequence constructor forms $A$ with $A_n=Z$ and each
successor bonding map $t$. Arbitrary bonding maps are its actual composites.

Source: derived here.
-/
def tower : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ :=
  Functor.ofOpSequence (X := fun _ => Z) (fun _ => twice)

private theorem tower_step (n : ℕ) :
    tower.map (homOfLE (Nat.le_succ n)).op = twice :=
  Functor.ofOpSequence_map_homOfLE_succ (fun _ => twice) n

/-- **Original even-stage selection.**
The schedule $r(n)=2n$ is the original monotone cofinal index map.

Source: derived here.
-/
def evenIndex (n : ℕ) : ℕ := 2 * n

/-- **The original even schedule is monotone.**
For $r(n)=2n$, $n\le m$ implies $r(n)\le r(m)$.

Source: derived here.
-/
theorem even_monotone : Monotone evenIndex := by
  intro n m h
  exact Nat.mul_le_mul_left 2 h

/-- **The original even schedule is cofinal.**
For each $n\in\mathbb N$, the actual stage $r(n)=2n$ lies above $n$.

Source: derived here.
-/
theorem even_cofinal : ∀ n, ∃ k, n ≤ evenIndex k := by
  intro n
  refine ⟨n, ?_⟩
  dsimp [evenIndex]
  omega

/-- **The actual alternating integer defect.**
Define $y_n=1$ in even degrees and $y_n=0$ in odd degrees.

Source: derived here.
-/
def pulse (n : ℕ) : ℤ := if n % 2 = 0 then 1 else 0

private theorem pulse_even (n : ℕ) : pulse (2 * n) = 1 := by
  simp [pulse, Nat.mul_mod]

private theorem pulse_odd (n : ℕ) : pulse (2 * n + 1) = 0 := by
  simp [pulse, Nat.add_mod, Nat.mul_mod]

private theorem pow_four_bound (n : ℕ) : n + 1 ≤ (4 : ℕ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    omega

private theorem integer_eq_zero_of_four_dvd (z : ℤ)
    (h : ∀ n : ℕ, (4 : ℤ) ^ n ∣ z) : z = 0 := by
  by_contra hz
  let n := z.natAbs + 1
  obtain ⟨k, hk⟩ := h n
  have hk0 : k ≠ 0 := by
    intro hzero
    apply hz
    simpa only [hzero, mul_zero] using hk
  have hkabs : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    apply hk0
    exact Int.natAbs_eq_zero.mp he)
  have habs : z.natAbs = (4 : ℕ) ^ n * k.natAbs := by
    simp only [hk, Int.natAbs_mul, Int.natAbs_pow]
  have hmul := Nat.mul_le_mul_left ((4 : ℕ) ^ n) hkabs
  have hlarge := pow_four_bound n
  dsimp [n] at hlarge
  rw [Nat.mul_one, ← habs] at hmul
  omega

private theorem pulse_pair (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = pulse n) (n : ℕ) :
    x (2 * n) = 1 + 4 * x (2 * (n + 1)) := by
  have he := h (2 * n)
  have ho := h (2 * n + 1)
  rw [pulse_even] at he
  rw [pulse_odd] at ho
  have hi : 2 * n + 1 + 1 = 2 * (n + 1) := by omega
  rw [hi] at ho
  omega

private theorem pulse_finite_telescoping (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = pulse n) (n : ℕ) :
    3 * x 0 + 1 = (4 : ℤ) ^ n * (3 * x (2 * n) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      3 * x 0 + 1 = (4 : ℤ) ^ n * (3 * x (2 * n) + 1) := ih
      _ = (4 : ℤ) ^ n * (4 * (3 * x (2 * (n + 1)) + 1)) := by
        rw [pulse_pair x h n]
        ring
      _ = (4 : ℤ) ^ (n + 1) * (3 * x (2 * (n + 1)) + 1) := by
        rw [pow_succ]
        ring

/-- **The alternating defect is not an integer boundary.**

Here $y_n=1$ for even $n$ and $y_n=0$ for odd $n$, with all coordinates in $\mathbb Z$.
There is no sequence $x_n\in\mathbb Z$ with $x_n-2x_{n+1}=y_n$ for all $n$.
Finite telescoping would force $3x_0+1$ to be divisible by every $4^m$, hence zero.

Source: derived here.
-/
theorem pulse_not_boundary : ¬ ∃ x : ℕ → ℤ, ∀ n, x n - 2 * x (n + 1) = pulse n := by
  rintro ⟨x, h⟩
  have hz : 3 * x 0 + 1 = 0 := integer_eq_zero_of_four_dvd _ (fun n =>
    ⟨3 * x (2 * n) + 1, pulse_finite_telescoping x h n⟩)
  omega

private theorem moduleIso_return {M N : ModuleCat.{0} ℤ} (e : M ≅ N) (x : M) :
    e.inv.hom (e.hom.hom x) = x := by
  have h := congrArg (fun f : M ⟶ M => f.hom x) e.hom_inv_id
  exact h

private theorem moduleIso_injective {M N : ModuleCat.{0} ℤ} (e : M ≅ N) :
    Function.Injective e.hom.hom := by
  intro x y h
  calc
    x = e.inv.hom (e.hom.hom x) := (moduleIso_return e x).symm
    _ = e.inv.hom (e.hom.hom y) := congrArg e.inv.hom h
    _ = y := moduleIso_return e y

private theorem product_chart_coordinate (A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (x : sequentialProduct A) (n : ℕ) :
    (ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).hom.hom x n =
      (Pi.π (fun n : ℕ => A.obj (op n)) n).hom x := by
  have h := congrArg (fun f : sequentialProduct A ⟶ A.obj (op n) => f.hom x)
    (ModuleCat.piIsoPi_hom_ker_subtype (Z := fun n : ℕ => A.obj (op n)) n)
  exact h

private theorem product_inverse_coordinate (A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ)
    (x : ∀ n : ℕ, A.obj (op n)) (n : ℕ) :
    (Pi.π (fun n : ℕ => A.obj (op n)) n).hom
      ((ModuleCat.piIsoPi (fun n : ℕ => A.obj (op n))).inv.hom x) = x n := by
  have h := congrArg
    (fun f : ModuleCat.of ℤ (∀ n : ℕ, A.obj (op n)) ⟶ A.obj (op n) => f.hom x)
    (ModuleCat.piIsoPi_inv_kernel_ι (Z := fun n : ℕ => A.obj (op n)) n)
  exact h

/-- **The alternating defect in the original chosen categorical product.**

Here $C=\operatorname{ModuleCat}_{\mathbb Z}$ and $A_n=\mathbb Z$ with every successor map
multiplication by two; $y_n$ is the alternating $1,0$ sequence.
Let $P_A$ be the actual native product of the integer tower. Its element $y$
is the inverse product chart applied to the original alternating coordinates.

Source: derived here.
-/
def pulseVector : sequentialProduct tower :=
  (ModuleCat.piIsoPi (fun n : ℕ => tower.obj (op n))).inv.hom pulse

private theorem pulseVector_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom pulseVector = pulse n :=
  product_inverse_coordinate tower pulse n

private theorem difference_coordinate (x : sequentialProduct tower) (n : ℕ) :
    (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom ((sequentialDifference tower).hom x) =
      (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom x -
        2 * (Pi.π (fun n : ℕ => tower.obj (op n)) (n + 1)).hom x := by
  have h := congrArg (fun f : sequentialProduct tower ⟶ tower.obj (op n) => f.hom x)
    (sequentialDifference_π tower n)
  change (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom
      ((sequentialDifference tower).hom x) =
    (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom x -
      (tower.map (homOfLE (Nat.le_succ n)).op).hom
        ((Pi.π (fun n : ℕ => tower.obj (op n)) (n + 1)).hom x) at h
  rw [tower_step, twice_apply] at h
  exact h

/-- **The original integer Roos cokernel class.**

Here $A_n=\mathbb Z$ with successor multiplication by two and $y_n=1,0$ in alternating degrees;
$L^1(A)$ means the original cokernel of $D_A$.
The element $[y]\in\operatorname{coker}D_A$ is the actual native cokernel
projection applied to `pulseVector`.

Source: derived here.
-/
def pulseClass : sequentialLimOne tower := (sequentialLimOneπ tower).hom pulseVector

/-- **The actual integer cokernel class is nonzero.**

Here $A_n=\mathbb Z$ with successor multiplication by two and $y_n=1,0$ in alternating degrees;
the original class is $[y]=\pi_A(y)$.
The native cokernel-range quotient and the original product projections reduce
$[y]=0$ to the impossible integer boundary equations proved above.

Source: derived here.
-/
theorem pulseClass_nonzero : pulseClass ≠ 0 := by
  intro hz
  let e := ModuleCat.cokernelIsoRangeQuotient (sequentialDifference tower)
  have hchar := congrArg
    (fun f : sequentialProduct tower ⟶
      ModuleCat.of ℤ ((sequentialProduct tower) ⧸
        (sequentialDifference tower).hom.range) => f.hom pulseVector)
    (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom
      (f := sequentialDifference tower))
  change e.hom.hom pulseClass = (sequentialDifference tower).hom.range.mkQ pulseVector
    at hchar
  have hq : (sequentialDifference tower).hom.range.mkQ pulseVector = 0 := by
    rw [← hchar, hz, map_zero]
  have hrange : pulseVector ∈ (sequentialDifference tower).hom.range := by
    exact (Submodule.Quotient.mk_eq_zero
      (p := (sequentialDifference tower).hom.range)).mp
        (by simpa only [Submodule.mkQ_apply] using hq)
  obtain ⟨x, hx⟩ := hrange
  apply pulse_not_boundary
  refine ⟨fun n => (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom x, ?_⟩
  intro n
  have h := congrArg (Pi.π (fun n : ℕ => tower.obj (op n)) n).hom hx
  rw [difference_coordinate, pulseVector_coordinate] at h
  exact h

private theorem intervalSum_two (A : ℕᵒᵖ ⥤ ModuleCat.{0} ℤ) (n : ℕ) :
    intervalSum A n 2 = Pi.π (fun n : ℕ => A.obj (op n)) n +
      Pi.π (fun n : ℕ => A.obj (op n)) (n + 1) ≫
        bonding A n (n + 1) (Nat.le_succ n) := by
  simpa only [intervalSum_one] using intervalSum_add A n 1 1

/-- **Actual selected product with constant-one coordinates.**

Here $A_n=\mathbb Z$ with successor multiplication by two, $r(n)=2n$, and $r^*A$ is the actual
selected sequence.
For the even selected tower $r^*A$, `selectedOne` is the original native
product element whose every coordinate is the integer one.

Source: derived here.
-/
def selectedOne : sequentialProduct (even_monotone.functor.op ⋙ tower) :=
  (ModuleCat.piIsoPi
    (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n))).inv.hom (fun _ => 1)

private theorem selectedOne_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n).hom
      selectedOne = 1 := product_inverse_coordinate _ (fun _ => 1) n

/-- **The selected integer tower has the actual doubled bonding composite.**

Here $A_n=\mathbb Z$ with successor multiplication by two and $r(n)=2n$ is the original even
schedule.
At every successor of the even selected tower, the original map is $t;t$.
Its underlying linear map is multiplication by four.

Source: derived here.
-/
theorem selected_tower_step (n : ℕ) :
    (even_monotone.functor.op ⋙ tower).map (homOfLE (Nat.le_succ n)).op =
      twice ≫ twice := by
  change tower.map (homOfLE (even_monotone (Nat.le_succ n))).op = twice ≫ twice
  have hi : evenIndex (n + 1) = 2 * n + 1 + 1 := by dsimp [evenIndex]; omega
  rw [hi]
  change tower.map (homOfLE (show 2 * n ≤ 2 * n + 1 + 1 by omega)).op = twice ≫ twice
  calc
    tower.map (homOfLE (show 2 * n ≤ 2 * n + 1 + 1 by omega)).op =
        tower.map ((homOfLE (Nat.le_succ (2 * n + 1))).op ≫
          (homOfLE (Nat.le_succ (2 * n))).op) := by
      congr 1
      apply Subsingleton.elim
    _ = tower.map (homOfLE (Nat.le_succ (2 * n + 1))).op ≫
        tower.map (homOfLE (Nat.le_succ (2 * n))).op := tower.map_comp _ _
    _ = twice ≫ twice := by rw [tower_step, tower_step]

/-- **The original selected bonding map multiplies integers by four.**

Here $A_n=\mathbb Z$ with successor multiplication by two and $r(n)=2n$ is the original even
schedule.
For every $x\in\mathbb Z$ and selected successor $n$,
$(r^*A)(n+1\to n)(x)=4x$.

Source: derived here.
-/
theorem selected_tower_step_apply (n : ℕ) (x : ℤ) :
    ((even_monotone.functor.op ⋙ tower).map (homOfLE (Nat.le_succ n)).op).hom x =
      4 * x := by
  rw [selected_tower_step]
  change twice.hom (twice.hom x) = 4 * x
  rw [twice_apply, twice_apply]
  ring

/-- **The finite even defect map sends alternating coordinates to one.**

Here $A_n=\mathbb Z$ with successor multiplication by two, $r(n)=2n$, and $y_n=1,0$ in
alternating degrees.
For the original maps, $Q_r(y)_n=y_{2n}+2y_{2n+1}=1$ for every $n$.
This is degree-one finite-defect transport, with its original coefficient two.

Source: derived here.
-/
theorem even_defect_coordinate (n : ℕ) :
    (Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n).hom
      ((defectRestriction evenIndex even_monotone tower).hom pulseVector) = 1 := by
  have h := congrArg
    (fun f : sequentialProduct tower ⟶ tower.obj (op (evenIndex n)) => f.hom pulseVector)
    (defectRestriction_π evenIndex even_monotone tower n)
  have hi : evenIndex (n + 1) - evenIndex n = 2 := by dsimp [evenIndex]; omega
  rw [hi, intervalSum_two] at h
  change (Pi.π (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)) n).hom
      ((defectRestriction evenIndex even_monotone tower).hom pulseVector) =
    (Pi.π (fun n : ℕ => tower.obj (op n)) (2 * n)).hom pulseVector +
      (tower.map (homOfLE (Nat.le_succ (2 * n))).op).hom
        ((Pi.π (fun n : ℕ => tower.obj (op n)) (2 * n + 1)).hom pulseVector) at h
  rw [tower_step, twice_apply, pulseVector_coordinate, pulseVector_coordinate,
    pulse_even, pulse_odd] at h
  simpa using h

/-- **The selected degree-one product element is the original constant-one element.**

Here $A_n=\mathbb Z$ with successor multiplication by two, $r(n)=2n$, and $y_n=1,0$ in
alternating degrees.
The coordinate computation gives $Q_r(y)=\mathbf1$ in the actual selected product.

Source: derived here.
-/
theorem even_defect_vector :
    (defectRestriction evenIndex even_monotone tower).hom pulseVector = selectedOne := by
  apply moduleIso_injective
    (ModuleCat.piIsoPi (fun n : ℕ => (even_monotone.functor.op ⋙ tower).obj (op n)))
  funext n
  rw [product_chart_coordinate, product_chart_coordinate,
    even_defect_coordinate, selectedOne_coordinate]

/-- **The cofinal Iso transports the original nonzero class to constant-one.**

Here $A_n=\mathbb Z$ with successor multiplication by two, $r(n)=2n$, and $y_n=1,0$ in
alternating degrees.
For $e:L^1(A)\cong L^1(r^*A)$ constructed above,
$e([y])=\pi_{r^*A}(\mathbf1)$, using the original projection characteristic.

Source: derived here.
-/
theorem cofinal_class_value :
    (cofinalLimOneIso evenIndex even_monotone even_cofinal tower).hom.hom pulseClass =
      (sequentialLimOneπ (even_monotone.functor.op ⋙ tower)).hom selectedOne := by
  have h := congrArg
    (fun f : sequentialProduct tower ⟶
      sequentialLimOne (even_monotone.functor.op ⋙ tower) => f.hom pulseVector)
    (cofinalLimOneIso_projection evenIndex even_monotone even_cofinal tower)
  change (cofinalLimOneIso evenIndex even_monotone even_cofinal tower).hom.hom pulseClass =
    (sequentialLimOneπ (even_monotone.functor.op ⋙ tower)).hom
      ((defectRestriction evenIndex even_monotone tower).hom pulseVector) at h
  rw [even_defect_vector] at h
  exact h

/-- **The actual selected constant-one class remains nonzero.**

Here $A_n=\mathbb Z$ with successor multiplication by two and $r(n)=2n$; $L^1(r^*A)$ is its
actual sequential-difference cokernel.
The proved cofinal Iso reflects zero, so
$\pi_{r^*A}(\mathbf1)\ne0$ in the actual selected integer cokernel.

Source: derived here.
-/
theorem selectedOneClass_nonzero :
    (sequentialLimOneπ (even_monotone.functor.op ⋙ tower)).hom selectedOne ≠ 0 := by
  intro h
  apply pulseClass_nonzero
  apply moduleIso_injective (cofinalLimOneIso evenIndex even_monotone even_cofinal tower)
  rw [cofinal_class_value, h, map_zero]

/-- **Original triple-stage selection for the same integer tower.**
For the integer tower $A$ with successor multiplication by two, put $s(n)=3n$.

Source: derived here.
-/
def tripleIndex (n : ℕ) : ℕ := 3 * n

/-- **The original triple schedule is monotone.**
For $s(n)=3n$, $n\le m$ implies $s(n)\le s(m)$.

Source: derived here.
-/
theorem triple_monotone : Monotone tripleIndex := by
  intro n m h
  exact Nat.mul_le_mul_left 3 h

/-- **The original triple schedule is cofinal.**
For every natural stage $n$, the actual selected stage $s(n)=3n$ lies above it.

Source: derived here.
-/
theorem triple_cofinal : ∀ n, ∃ k, n ≤ tripleIndex k := by
  intro n
  refine ⟨n, ?_⟩
  dsimp [tripleIndex]
  omega

/-- **Original ordering of the two integer cofinal schedules.**
For all $n$, the original indices satisfy $r(n)=2n\le3n=s(n)$.

Source: derived here.
-/
theorem even_le_triple : ∀ n, evenIndex n ≤ tripleIndex n := by
  intro n
  dsimp [evenIndex, tripleIndex]
  omega

/-- **The original bonding coefficient between triple and even towers.**
For $A_n=\mathbb Z$ with successor multiplication by two,
$\beta:s^*A\to r^*A$ is the actual refinement from $2n\le3n$.

Source: derived here.
-/
def refinementCoefficient : triple_monotone.functor.op ⋙ tower ⟶
    even_monotone.functor.op ⋙ tower :=
  towerRefinement tower evenIndex tripleIndex even_monotone triple_monotone even_le_triple

/-- **The original refinement component at stage one is doubling.**
The component of $\beta$ at $n=1$ is the original bonding map from degree
three to degree two, hence the morphism $t=2\cdot1_Z$.

Source: derived here.
-/
theorem refinementCoefficient_one : refinementCoefficient.app (op 1) = twice := by
  change tower.map (homOfLE (show 2 ≤ 3 by decide)).op = twice
  exact Functor.ofOpSequence_map_homOfLE_succ (fun _ => twice) 2

/-- **The actual refinement coefficient is not surjective at stage one.**
The component $\beta_1$ is multiplication by two on integers, and misses one.

Source: derived here.
-/
theorem refinementCoefficient_one_not_surjective :
    ¬ Function.Surjective (refinementCoefficient.app (op 1)).hom := by
  intro h
  obtain ⟨x, hx⟩ := h (1 : ℤ)
  rw [refinementCoefficient_one, twice_apply] at hx
  omega

/-- **The original non-surjective coefficient still gives a cofinal cokernel Iso.**
For the actual integer refinement $\beta:s^*A\to r^*A$,
the induced map $L^1(\beta)$ is an Iso by the two intrinsic cofinal schedules.

Source: derived here.
-/
theorem refinementCoefficient_limOne_isIso : IsIso (sequentialLimOneMap refinementCoefficient) :=
  cofinalLimOne_refinement_isIso evenIndex tripleIndex even_monotone triple_monotone
    even_cofinal triple_cofinal even_le_triple tower

end CofinalIntegerCokernel
