/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.PairOuter

/-!
# The pair stage of the grid-matrix emitter is polynomial-time

`isPolyTime_pairStage`: for every rule `f` and bound `D`, the map sending a bit list `x` to
`pairStage f (parseItems D x)` is polynomial-time.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine

open Turing Function MetaMathlibExt MetaMathlibExt.TM2Program

variable {D : ℕ} (f : ℕ → ℕ → Cmp → Cmp → Cmp → Bool)

/- Stacks after the outer walk. -/
def owalkW (w : W) (l J₀ : List Bool) : W :=
  { w with
    I := []
    n := List.replicate (parseItems D l).length true ++ w.n
    buf := ((parseItems D l).flatMap fun x => row f x (parseItems D J₀)).reverse ++ w.buf }

/- The cost of one outer item. -/
def ocost (L J : ℕ) : ℕ := J * (40 * (L + J) + 101) + 2 * L + J + 20

theorem ocost_mono {L L' J : ℕ} (h : L ≤ L') : ocost L J ≤ ocost L' J := by
  unfold ocost
  have := Nat.mul_le_mul (Nat.le_refl J) (show 40 * (L + J) + 101 ≤ 40 * (L' + J) + 101 by omega)
  omega

theorem owalk_run (J₀ : List Bool) : ∀ (l : List Bool) (v : Bool) (w : W), w.I = l →
    w.J = J₀ → w.Jb = [] → w.cn = (fun _ => []) → (∀ y, w.cm y = []) → w.ta = [] →
    w.tb = [] → ∃ v', RunLe (prog (D := D) f) (l.length * ocost l.length J₀.length + 1)
      ⟨some .top, v, w.S⟩ ⟨some .f1, v', (owalkW (D := D) f w l J₀).S⟩ := by
  suffices H : ∀ n (l : List Bool), l.length = n → ∀ (v : Bool) (w : W), w.I = l →
      w.J = J₀ → w.Jb = [] → w.cn = (fun _ => []) → (∀ y, w.cm y = []) → w.ta = [] →
      w.tb = [] → ∃ v', RunLe (prog (D := D) f) (l.length * ocost l.length J₀.length + 1)
        ⟨some .top, v, w.S⟩ ⟨some .f1, v', (owalkW (D := D) f w l J₀).S⟩ from
    fun l => H _ l rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    intro l hn v w hI hJ hJb hcn hcm hta htb
    by_cases hl : l = []
    · subst hl
      refine ⟨false, (Run.single ?_ : Run (prog (D := D) f) 1 _ _).le (by simp)⟩
      simp [prog, TM2.stepAux, W.S, hI, owalkW]
      cases w; simp_all
    · obtain ⟨v₁, r1⟩ := oitem_run f l J₀ hl v w hI hJ hJb hcn hcm hta htb
      have hlt := length_irest_lt hl
      obtain ⟨v₂, r2⟩ := ihn _ (hn ▸ hlt) (irest l) rfl v₁ (oitemW (D := D) f w l J₀) rfl
        (by simpa [oitemW] using hJ) (by simpa [oitemW] using hJb) (by simpa [oitemW] using hcn)
        (by simpa [oitemW] using hcm) (by simpa [oitemW] using hta) (by simpa [oitemW] using htb)
      have hw : owalkW (D := D) f (oitemW (D := D) f w l J₀) (irest l) J₀ =
          owalkW (D := D) f w l J₀ := by
        simp only [owalkW, oitemW, parseItems_cons hl, List.length_cons, List.flatMap_cons]
        congr 1
        · rw [List.replicate_succ', List.append_assoc]; rfl
        · simp [item1]
      rw [hw] at r2
      refine ⟨v₂, (r1.trans r2).mono ?_⟩
      have h1 := ocost_mono (J := J₀.length) (Nat.le_of_lt hlt)
      have h2 := Nat.mul_le_mul (Nat.le_refl (irest l).length) h1
      have h3 : (irest l).length * ocost l.length J₀.length + ocost l.length J₀.length ≤
          l.length * ocost l.length J₀.length := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hlt
      unfold ocost at *
      omega

theorem dup_run : ∀ (t : List Bool) (v : Bool) (w : W), w.tmp = t →
    Run (prog (D := D) f) (t.length + 1) ⟨some .cp2, v, w.S⟩
      ⟨some .top, false, {w with tmp := [], I := t.reverse ++ w.I, J := t.reverse ++ w.J}.S⟩ := by
  intro t
  induction t with
  | nil =>
    intro v w h
    refine Run.single ?_
    simp [prog, TM2.stepAux, W.S, h]
    cases w; simp_all
  | cons b t ih =>
    intro v w h
    have r1 : Run (prog (D := D) f) 1 ⟨some .cp2, v, w.S⟩
        ⟨some .cp2, b, {w with tmp := t, I := b :: w.I, J := b :: w.J}.S⟩ :=
      Run.single (by simp [prog, TM2.stepAux, W.S, h, upd_tmp, upd_I, upd_J])
    have r2 := ih b {w with tmp := t, I := b :: w.I, J := b :: w.J} rfl
    have r := r1.trans r2
    rw [show 1 + (t.length + 1) = (b :: t).length + 1 by simp; omega] at r
    simpa using r


/- The initial stacks. -/
def W₀ (x : List Bool) : W :=
  ⟨x, [], [], [], [], fun _ => [], fun _ => [], [], [], [], [], []⟩

theorem total_run (x : List Bool) : ∃ (v : Bool) (S' : ∀ _ : K, List Bool),
    RunLe (prog (D := D) f) (300 * (x.length + 1) ^ 3) ⟨some .cp1, false, (W₀ x).S⟩
      ⟨some .done, v, S'⟩ ∧ S' .out = pairStage f (parseItems D x) := by
  set X := x.length
  set xs := parseItems D x
  obtain ⟨v₁, r1⟩ := moveAll_run (D := D) f .cp1 .cp2 .inp .tmp rfl (by simp) x false (W₀ x).S rfl
  have e1 : update (update (W₀ x).S .inp []) .tmp (x.reverse ++ (W₀ x).S .tmp) =
      ({W₀ x with inp := [], tmp := x.reverse} : W).S := by
    rw [upd_inp, upd_tmp]; simp [W.S, W₀]
  rw [e1] at r1
  set w₂ : W := {W₀ x with inp := [], tmp := [], I := x, J := x}
  have r2 : Run (prog (D := D) f) (x.length + 1)
      ⟨some .cp2, v₁, ({W₀ x with inp := [], tmp := x.reverse} : W).S⟩
      ⟨some .top, false, w₂.S⟩ := by
    simpa [w₂, W₀] using dup_run (D := D) f x.reverse v₁ {W₀ x with inp := [], tmp := x.reverse}
      rfl
  obtain ⟨v₃, r3⟩ := owalk_run (D := D) f x x false w₂ rfl rfl rfl rfl (fun _ => rfl) rfl rfl
  set w₃ := owalkW (D := D) f w₂ x x
  have hbuf : w₃.buf = (pairBits f xs).reverse := by simp [w₃, owalkW, w₂, W₀, pairBits, row, xs]
  have hn : w₃.n = List.replicate xs.length true := by simp [w₃, owalkW, w₂, W₀, xs]
  have hout : w₃.out = [] := by simp [w₃, owalkW, w₂, W₀]
  obtain ⟨v₄, r4⟩ := moveAll_run (D := D) f .f1 .f2 .buf .out rfl (by simp)
    (pairBits f xs).reverse v₃ w₃.S (by simp [W.S, hbuf])
  set S₄ := update (update w₃.S .buf []) .out ((pairBits f xs).reverse.reverse ++ w₃.S .out)
  have h4o : S₄ .out = pairBits f xs := by simp [S₄, W.S, hout]
  have h4n : S₄ .n = List.replicate xs.length true := by simp [S₄, W.S, hn]
  have r5 : Run (prog (D := D) f) 1 ⟨some .f2, v₄, S₄⟩
      ⟨some .f3, v₄, update S₄ .out (false :: S₄ .out)⟩ :=
    Run.single (by simp [prog, TM2.stepAux])
  have r6 := xfer_run (M := prog (D := D) f) (self := .f3) (next := .done) (k := .n)
    (ps := [⟨.out, true⟩]) rfl (by simp) (by simp) true xs.length v₄
    (update S₄ .out (false :: S₄ .out)) (by simp [update_of_ne, h4n])
  refine ⟨_, _, (((((r1.le le_rfl).trans (r2.le le_rfl)).trans r3).trans (r4.le le_rfl)).trans
    (r5.le le_rfl) |>.trans (r6.le le_rfl)).mono ?_, ?_⟩
  · have hN : xs.length ≤ X := length_parseItems_le x
    have hP : (pairBits f xs).length = xs.length * xs.length := by
      simp [pairBits, List.length_flatMap, List.sum_replicate]
    have hNN : xs.length * xs.length ≤ X * X := Nat.mul_le_mul hN hN
    simp only [List.length_reverse, hP]
    unfold ocost
    nlinarith [hNN, hN]
  · simp [addU, h4o, pairStage, unary]

/-- **The pair stage is polynomial-time.** Let $D \in \mathbb{N}$ and let $f$ be a Boolean rule on
two natural numbers and three outcomes of comparing coordinates. Read a bitstring as a list of
items $(d, a, b, c)$ of four unary blocks each, with $d$ clamped at $D$. The map that sends a
bitstring to the number $n$ of its items in unary followed by the $n^2$ bits
$f(d, d', \mathrm{cmp}(a, a'), \mathrm{cmp}(b, b'), \mathrm{cmp}(c, c'))$ over all ordered pairs of
items $(d, a, b, c), (d', a', b', c')$, the first item varying slowest, is polynomial-time
computable. Here $\mathrm{cmp}(a, a')$ records whether $a' < a$, $a' = a$, $a' = a + 1$ or
$a' > a + 1$. -/
theorem isPolyTime_pairStage :
    ComplexityTheory.IsPolyTime fun x => pairStage f (parseItems D x) := by
  let c : Cslib.Complexity.Host.Comp := {
    K := K
    Γ := fun _ => Bool
    L := Lab D
    prog := prog f
    ks := Finset.univ.toList
    ks_nodup := Finset.nodup_toList _
    mem_ks := by simp }
  refine Cslib.Complexity.Host.isPolyTime_reduction (c := c) (cX := K.inp) (cO := K.out)
    (gX := id) (start := Lab.cp1) (done := Lab.done) (Equiv.refl Bool)
    (fun x => pairStage f (parseItems D x)) (Polynomial.C 300 * (Polynomial.X + 1) ^ 3) rfl ?_
  intro x
  obtain ⟨v, S, h, ho⟩ := total_run (D := D) f x
  have hin : update (fun _ : K => ([] : List Bool)) K.inp (x.map id) = (W₀ x).S := by
    funext k; cases k <;> simp [W₀, W.S, update]
  refine ⟨v, S, ?_, by rw [ho]; exact (List.map_id _).symm⟩
  change RunLe (prog f) _ ⟨some Lab.cp1, false, update (fun _ : K => ([] : List Bool)) K.inp
    (x.map id)⟩ ⟨some Lab.done, v, S⟩
  rw [hin]
  simpa [Polynomial.eval_mul, Polynomial.eval_pow] using h

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Grid.PairMachine
