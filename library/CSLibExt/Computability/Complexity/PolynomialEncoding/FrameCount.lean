/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Host
public import CSLibExt.Computability.Complexity.FramedCNF.Block
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.ClosestValidityTools
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import CSLibExt.Computability.CookLevin
import Mathlib.Tactic.Linarith

/-!
# Multiplicities of frames

`countCheck dir x u` reads `x` as a sequence of self-delimiting frames $s_1, \dots, s_n$ and
compares, for every $i$, the number of indices $j$ with $s_j = s_i$ with the length of `u`: with
`dir = true` it accepts when every frame occurs at least $|u|$ times, and with `dir = false` when
every frame occurs fewer than $|u|$ times. It rejects when `x` is not a sequence of complete
frames. A multi-stack machine decides it in polynomial time (`isPolyTime_countCheck`): for each
frame it copies the whole input and a counter holding `u`, compares the frame with every frame of
the copy, removes one counter bit per match, and finally tests whether the counter is empty.
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.FrameCount

open Turing Function MetaMathlibExt BitstringEncoding TM2Program
open Cslib.Complexity ClosestValidityTools FrameMap

/-- **The block-multiplicity check.** Write
$\delta(s) = (\mathrm{true}, s_1, \dots, \mathrm{true}, s_k, \mathrm{false})$ for the
self-delimiting form of a bit string $s = (s_1, \dots, s_k)$ and $|u|$ for the length of a bit
string $u$. For a bit $d$ and bit strings $x$ and $u$, the check $\chi_d(x, u)$ is the bit
$\mathrm{false}$ when $x$ is not a concatenation of self-delimiting forms of bit strings. When
$x = \delta(s_1) \cdots \delta(s_n)$ with $n \ge 0$ (the bit strings $s_1, \dots, s_n$ are then
determined by $x$), let $N_i$ be the number of indices $j \in \{1, \dots, n\}$ with
$s_j = s_i$. Then $\chi_d(x, u)$ is $\mathrm{true}$ exactly when $|u| \le N_i$ for every
$i \in \{1, \dots, n\}$ if $d = \mathrm{true}$, and exactly when $N_i < |u|$ for every such $i$ if
$d = \mathrm{false}$. In particular $\chi_d(x, u) = \mathrm{true}$ when $x$ is empty.

Source: derived here. -/
def countCheck (dir : Bool) (x u : List Bool) : Bool :=
  match undelimitBlocks x with
  | none => false
  | some ss => ss.all fun s => decide (u.length ≤ ss.count s) == dir

/-- **Stacks of the block-multiplicity machine.** The type $K$ of the ten stacks of the multi-stack
Turing machine that decides the block-multiplicity check: the input, a full copy of the input, a
copy being scanned, the bound, the counter, the target block, the candidate block, two scratch
stacks for comparing blocks, and a buffer for copying. Equality of stacks is decidable.

Source: derived here. -/
inductive K | src | full | scan | bound | ctr | tgt | cand | pa | pb | tmp
  deriving DecidableEq

instance instFintypeK : Fintype K where
  elems := ⟨↑[K.src, .full, .scan, .bound, .ctr, .tgt, .cand, .pa, .pb, .tmp], by decide⟩
  complete k := by cases k <;> decide

/-- **Labels of the block-multiplicity machine.** The type $L$ of the twenty labels of the
multi-stack Turing machine that decides the block-multiplicity check: two labels that copy the
input to the full copy; the head of the outer loop over the blocks of the input; reading the
target block; two labels that copy the full copy to the scanned stack and two that copy the bound
to the counter; the head of the inner loop over the scanned stack; reading a candidate block;
comparing it with the target; removing one bit from the counter; restoring the target; two labels
that clear the candidate block and the first scratch stack; the judgement after an inner loop;
two labels that clear the target and the counter; and the accepting and the rejecting label.
Equality of labels is decidable.

Source: derived here. -/
inductive Lab | cpF1 | cpF2 | outer | readT | cpS1 | cpS2 | cpU1 | cpU2 | inner | readD | cmp
  | dec | rest | clrD | clrP | judge | clrT | clrC | yes | no
  deriving DecidableEq

instance instFintypeLab : Fintype Lab where
  elems := ⟨↑[Lab.cpF1, .cpF2, .outer, .readT, .cpS1, .cpS2, .cpU1, .cpU2, .inner, .readD, .cmp,
    .dec, .rest, .clrD, .clrP, .judge, .clrT, .clrC, .yes, .no], by decide⟩
  complete l := by cases l <;> decide

/-- **The block-multiplicity machine.** For a bit $d$, the multi-stack Turing machine with the
ten stacks and the twenty labels of the block-multiplicity machine, every stack over the alphabet
$\{\mathrm{true}, \mathrm{false}\}$, and a Boolean internal state, that runs as follows when
started at the first label that copies the input, with a bit string $x$ on the input stack, a bit
string $u$ on the bound stack and every other stack empty. It copies $x$ to the full copy. Then,
while the input stack is nonempty, it reads the first self-delimiting block of the input stack as
the target $t$, copies the full copy to the scanned stack and the bound to the counter, and reads
the scanned stack block by block, comparing each block with $t$, removing one bit from the counter
when they are equal, and restoring $t$. Once the scanned stack is empty, it clears the target and
the counter and goes on with the next block of the input if the counter is empty when
$d = \mathrm{true}$, or nonempty when $d = \mathrm{false}$; otherwise it halts at the rejecting
label. It halts at the accepting label when the input stack is empty, and at the rejecting label
when a stack it reads does not begin with a self-delimiting block.

Source: derived here. -/
def prog (dir : Bool) : Lab → TM2.Stmt (fun _ : K => Bool) Lab Bool
  | .cpF1 => moveB .src .tmp some id .cpF1 .cpF2
  | .cpF2 => splitB .tmp .src .full some id id .cpF2 .outer
  | .outer => .peek .src (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .readT) (.goto fun _ => .yes)
  | .readT => FramedCNF.Block.read .src .tgt some id .readT .cpS1 .no
  | .cpS1 => moveB .full .tmp some id .cpS1 .cpS2
  | .cpS2 => splitB .tmp .full .scan some id id .cpS2 .cpU1
  | .cpU1 => moveB .bound .tmp some id .cpU1 .cpU2
  | .cpU2 => splitB .tmp .bound .ctr some id id .cpU2 .inner
  | .inner => .peek .scan (fun _ o => o.isSome) <|
      .branch id (.goto fun _ => .readD) (.goto fun _ => .judge)
  | .readD => FramedCNF.Block.read .scan .cand some id .readD .cmp .no
  | .cmp => cmpB .cand .tgt .pa .pb some some id id .cmp .dec .rest
  | .dec => .pop .ctr (fun s _ => s) (.goto fun _ => .rest)
  | .rest => moveB .pb .tgt some id .rest .clrD
  | .clrD => cleanS [.cand] .clrD .clrP
  | .clrP => cleanS [.pa] .clrP .inner
  | .judge => .peek .ctr (fun _ o => decide (o.isNone = dir)) <|
      .branch id (.goto fun _ => .clrT) (.goto fun _ => .no)
  | .clrT => cleanS [.tgt] .clrT .clrC
  | .clrC => cleanS [.ctr] .clrC .outer
  | .yes | .no => .halt

/-- **Stack contents of the block-multiplicity machine.** For ten bit strings
$a_1, \dots, a_{10}$, the contents of the stacks of the block-multiplicity machine that put $a_1$
on the input, $a_2$ on the full copy, $a_3$ on the scanned copy, $a_4$ on the bound, $a_5$ on the
counter, $a_6$ on the target block, $a_7$ on the candidate block, $a_8$ and $a_9$ on the two
scratch stacks, and $a_{10}$ on the copy buffer.

Source: derived here. -/
def st (src full scan bound ctr tgt cand pa pb tmp : List Bool) : K → List Bool
  | .src => src | .full => full | .scan => scan | .bound => bound | .ctr => ctr
  | .tgt => tgt | .cand => cand | .pa => pa | .pb => pb | .tmp => tmp

section Runs

variable (dir : Bool)

private theorem read_ok {self good bad : Lab} {a b : K}
    (hM : prog dir self = FramedCNF.Block.read a b some id self good bad) (hab : a ≠ b)
    (q r : List Bool) (v : Bool) (S : K → List Bool) (hS : S a = delimit q ++ r)
    (hb : S b = []) :
    RunLe (prog dir) (q.length + 1) ⟨some self, v, S⟩
      ⟨some good, false, update (update S a r) b q.reverse⟩ := by
  obtain ⟨S', hr, ha, hb', hk⟩ := FramedCNF.Block.run_delimit hM hab id (fun _ => rfl) q r v S
    (by simpa using hS)
  have he : S' = update (update S a r) b q.reverse := by
    funext k
    by_cases hkb : k = b
    · subst hkb; simpa [hb] using hb' 
    by_cases hka : k = a
    · subst hka; simp [update_of_ne hkb, ha]
    simp [update_of_ne hkb, update_of_ne hka, hk k hka hkb]
  exact (he ▸ hr).le le_rfl

/-- One frame of the inner scan: compare it with the target, count a match, clean up. -/
private theorem inner_frame (xs f u c p q r : List Bool) (v : Bool) :
    ∃ v', RunLe (prog dir) (5 * q.length + 7)
      ⟨some .inner, v, st xs f (delimit q ++ r) u c p.reverse [] [] [] []⟩
      ⟨some .inner, v', st xs f r u (if q = p then c.tail else c) p.reverse [] [] [] []⟩ := by
  have h₀ : RunLe (prog dir) 1
      ⟨some .inner, v, st xs f (delimit q ++ r) u c p.reverse [] [] [] []⟩
      ⟨some .readD, true, st xs f (delimit q ++ r) u c p.reverse [] [] [] []⟩ := by
    apply (Run.single ?_).le le_rfl
    cases q <;> rfl
  have h₁ := read_ok dir (self := .readD) (good := .cmp) (bad := .no) rfl (by decide) q r true
    (st xs f (delimit q ++ r) u c p.reverse [] [] [] []) rfl rfl
  have e₁ : update (update (st xs f (delimit q ++ r) u c p.reverse [] [] [] []) .scan r) .cand
      q.reverse = st xs f r u c p.reverse q.reverse [] [] [] := by
    funext k; cases k <;> simp [st]
  rw [e₁] at h₁
  obtain ⟨pre, v₂, S₂, hpu, hpw, -, hr₂, h2c, h2t, h2a, h2b, h2k⟩ :=
    cmpB_run (M := prog dir) (self := .cmp) (eqL := .dec) (neL := .rest) (a := K.cand)
      (b := K.tgt) (ta := .pa) (tb := .pb) (da := some) (db := some) (ea := id) (eb := id) rfl
      ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩ q.reverse p.reverse
      q.reverse [] p.reverse [] false (st xs f r u c p.reverse q.reverse [] [] [])
      (by simp [st]) (by simp [st]) (by simp [IsBitBlock]) (by simp [IsBitBlock]) rfl rfl
  have hS₂ : S₂ = st xs f r u c (p.reverse.drop pre.length) (q.reverse.drop pre.length)
      pre.reverse pre.reverse [] := by
    funext k
    cases k <;> first
      | simpa [st] using h2c | simpa [st] using h2t | simpa [st] using h2a
      | simpa [st] using h2b | exact h2k _ (by decide) (by decide) (by decide) (by decide)
  rw [hS₂] at hr₂
  have hpl : pre.length ≤ q.length := by simpa using hpu.length_le
  -- the counter step, taken only on a match
  have h₃ : ∃ v₃, RunLe (prog dir) 1
      ⟨some (if q.reverse = p.reverse then .dec else .rest), v₂,
        st xs f r u c (p.reverse.drop pre.length) (q.reverse.drop pre.length) pre.reverse
          pre.reverse []⟩
      ⟨some .rest, v₃, st xs f r u (if q = p then c.tail else c) (p.reverse.drop pre.length)
        (q.reverse.drop pre.length) pre.reverse pre.reverse []⟩ := by
    by_cases hqp : q = p
    · subst hqp
      refine ⟨v₂, (Run.single ?_).le le_rfl⟩
      simp only [↓reduceIte]
      simp only [prog, TM2.stepAux, TM2.Cfg.mk.injEq, true_and]
      funext k; cases k <;> simp [st]
    · have hr : q.reverse ≠ p.reverse := fun h => hqp (List.reverse_injective h)
      simp only [hr, hqp, ↓reduceIte]
      exact ⟨v₂, RunLe.refl _ _⟩
  obtain ⟨v₃, h₃⟩ := h₃
  obtain ⟨v₄, h₄⟩ := move_run (M := prog dir) (a := K.pb) (b := K.tgt) (self := .rest)
    (next := .clrD) rfl (by decide)
    (st xs f r u (if q = p then c.tail else c) (p.reverse.drop pre.length)
      (q.reverse.drop pre.length) pre.reverse pre.reverse []) v₃
  have hpre : pre ++ p.reverse.drop pre.length = p.reverse := by
    obtain ⟨t, ht⟩ := hpw
    rw [← ht, List.drop_left]
  have e₄ : update (update (st xs f r u (if q = p then c.tail else c)
      (p.reverse.drop pre.length) (q.reverse.drop pre.length) pre.reverse pre.reverse [])
      .pb []) .tgt (pre.reverse.reverse ++ p.reverse.drop pre.length) =
      st xs f r u (if q = p then c.tail else c) p.reverse (q.reverse.drop pre.length)
        pre.reverse [] [] := by
    funext k; cases k <;> simp [st, hpre]
  simp only [st, List.length_reverse] at h₄
  rw [show (update (update (st xs f r u (if q = p then c.tail else c)
      (p.reverse.drop pre.length) (q.reverse.drop pre.length) pre.reverse pre.reverse [])
      .pb []) .tgt (pre.reverse.reverse ++ p.reverse.drop pre.length)) = _ from e₄] at h₄
  have h₅ := clear_run (M := prog dir) (a := K.cand) (self := .clrD) (next := .clrP) rfl
    (st xs f r u (if q = p then c.tail else c) p.reverse (q.reverse.drop pre.length)
      pre.reverse [] []) v₄
  have e₅ : update (st xs f r u (if q = p then c.tail else c) p.reverse
      (q.reverse.drop pre.length) pre.reverse [] []) .cand [] =
      st xs f r u (if q = p then c.tail else c) p.reverse [] pre.reverse [] [] := by
    funext k; cases k <;> rfl
  rw [e₅] at h₅
  have h₆ := clear_run (M := prog dir) (a := K.pa) (self := .clrP) (next := .inner) rfl
    (st xs f r u (if q = p then c.tail else c) p.reverse [] pre.reverse [] []) false
  have e₆ : update (st xs f r u (if q = p then c.tail else c) p.reverse [] pre.reverse [] [])
      .pa [] = st xs f r u (if q = p then c.tail else c) p.reverse [] [] [] [] := by
    funext k; cases k <;> rfl
  rw [e₆] at h₆
  refine ⟨false, ((((((h₀.trans h₁).trans (hr₂.le le_rfl)).trans h₃).trans h₄).trans
    h₅).trans h₆).mono ?_⟩
  simp only [st, List.length_drop, List.length_reverse]
  omega

/-- The inner scan over a copy `s` of the input: it reaches the judgement with `c` shortened by the
number of frames of `s` equal to the target, or rejects if `s` is not a sequence of frames. -/
private theorem inner_run (xs f u p : List Bool) : ∀ (s c : List Bool) (v : Bool),
    ∃ v' S, RunLe (prog dir) (8 * s.length + 1)
      ⟨some .inner, v, st xs f s u c p.reverse [] [] [] []⟩
      ⟨some (if (undelimitBlocks s).isSome then .judge else .no), v', S⟩ ∧
      ∀ ds, undelimitBlocks s = some ds →
        S = st xs f [] u (c.drop (ds.count p)) p.reverse [] [] [] [] := by
  intro s
  induction h : s.length using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    intro c v
    cases s with
    | nil =>
      refine ⟨false, st xs f [] u c p.reverse [] [] [] [], (Run.single rfl).le (by omega), ?_⟩
      intro ds hds
      obtain rfl : ds = [] := by
        change some [] = some ds at hds
        exact (Option.some.inj hds).symm
      rfl
    | cons b x =>
      cases hu : undelimit (b :: x) with
      | none =>
        have hn := undelimitBlocks_of_undelimit_none (by simp) hu
        have h₀ : RunLe (prog dir) 1 ⟨some .inner, v, st xs f (b :: x) u c p.reverse [] [] [] []⟩
            ⟨some .readD, true, st xs f (b :: x) u c p.reverse [] [] [] []⟩ :=
          (Run.single rfl).le le_rfl
        obtain ⟨v', S', h₁⟩ := FramedCNF.Block.run_none (M := prog dir) (self := .readD)
          (good := .cmp) (bad := .no) (a := K.scan) (b := K.cand) rfl (by decide) id
          (fun _ => rfl) (b :: x) true (st xs f (b :: x) u c p.reverse [] [] [] []) (by simp [st])
          hu
        refine ⟨v', S', ?_, by simp [hn]⟩
        rw [hn]
        exact (h₀.trans h₁).mono (by rw [← h]; simp; omega)
      | some pr =>
        obtain ⟨q, r⟩ := pr
        have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        have hr : r.length < n := by
          rw [← h, he, List.length_append, length_delimit]; omega
        obtain ⟨v₁, h₁⟩ := inner_frame dir xs f u c p q r v
        obtain ⟨v₂, S, h₂, hS⟩ := ih r.length hr r rfl (if q = p then c.tail else c) v₁
        rw [he]
        refine ⟨v₂, S, ?_, ?_⟩
        · rw [blocks_delimit]
          have hb : ((undelimitBlocks r).map (q :: ·)).isSome = (undelimitBlocks r).isSome := by
            cases undelimitBlocks r <;> rfl
          rw [hb]
          exact (h₁.trans h₂).mono (by rw [← h, he, List.length_append, length_delimit]; omega)
        · intro ds hds
          rw [blocks_delimit] at hds
          obtain ⟨ds', hds', rfl⟩ := Option.map_eq_some_iff.mp hds
          rw [hS ds' hds', List.count_cons]
          by_cases hqp : q = p
          · subst hqp
            simp
          · simp [hqp]

/-- The judgement after an inner scan, and the cleanup before the next frame. -/
private theorem judge_run (xs f u p c : List Bool) (v : Bool) :
    ∃ v' S, RunLe (prog dir) (p.length + c.length + 3)
      ⟨some .judge, v, st xs f [] u c p.reverse [] [] [] []⟩
      ⟨some (if decide (c.isEmpty = dir) then .outer else .no), v', S⟩ ∧
      (decide (c.isEmpty = dir) = true → S = st xs f [] u [] [] [] [] [] []) := by
  have hpk : (c.head?.isNone) = c.isEmpty := by cases c <;> rfl
  by_cases hok : c.isEmpty = dir
  · have h₀ : RunLe (prog dir) 1 ⟨some .judge, v, st xs f [] u c p.reverse [] [] [] []⟩
        ⟨some .clrT, true, st xs f [] u c p.reverse [] [] [] []⟩ := by
      apply (Run.single ?_).le le_rfl
      simp [prog, TM2.stepAux, st, hpk, hok]
    have h₁ := clear_run (M := prog dir) (a := K.tgt) (self := .clrT) (next := .clrC) rfl
      (st xs f [] u c p.reverse [] [] [] []) true
    have e₁ : update (st xs f [] u c p.reverse [] [] [] []) .tgt [] =
        st xs f [] u c [] [] [] [] [] := by funext k; cases k <;> rfl
    rw [e₁] at h₁
    have h₂ := clear_run (M := prog dir) (a := K.ctr) (self := .clrC) (next := .outer) rfl
      (st xs f [] u c [] [] [] [] []) false
    have e₂ : update (st xs f [] u c [] [] [] [] []) .ctr [] =
        st xs f [] u [] [] [] [] [] [] := by funext k; cases k <;> rfl
    rw [e₂] at h₂
    refine ⟨false, _, ?_, fun _ => rfl⟩
    simp only [hok, decide_true, ↓reduceIte]
    exact ((h₀.trans h₁).trans h₂).mono (by simp [st]; omega)
  · refine ⟨false, st xs f [] u c p.reverse [] [] [] [], ?_, fun h => by simp_all⟩
    simp only [hok, decide_false, Bool.false_eq_true, ↓reduceIte]
    apply (Run.single ?_).le (by omega)
    simp [prog, TM2.stepAux, st, hpk, hok]

/-- One frame of the outer loop, on a sequence of frames `x0`. -/
private theorem outer_frame (x0 u p r : List Bool) (ss : List (List Bool))
    (hss : undelimitBlocks x0 = some ss) (v : Bool) :
    ∃ v' S, RunLe (prog dir) (10 * x0.length + 3 * u.length + 2 * p.length + 10)
      ⟨some .outer, v, st (delimit p ++ r) x0 [] u [] [] [] [] [] []⟩
      ⟨some (if (decide (u.length ≤ ss.count p) == dir) then .outer else .no), v', S⟩ ∧
      ((decide (u.length ≤ ss.count p) == dir) = true → S = st r x0 [] u [] [] [] [] [] []) := by
  have h₀ : RunLe (prog dir) 1 ⟨some .outer, v, st (delimit p ++ r) x0 [] u [] [] [] [] [] []⟩
      ⟨some .readT, true, st (delimit p ++ r) x0 [] u [] [] [] [] [] []⟩ := by
    apply (Run.single ?_).le le_rfl
    cases p <;> rfl
  have h₁ := read_ok dir (self := .readT) (good := .cpS1) (bad := .no) rfl (by decide) p r true
    (st (delimit p ++ r) x0 [] u [] [] [] [] [] []) rfl rfl
  have e₁ : update (update (st (delimit p ++ r) x0 [] u [] [] [] [] [] []) .src r) .tgt
      p.reverse = st r x0 [] u [] p.reverse [] [] [] [] := by
    funext k; cases k <;> simp [st]
  rw [e₁] at h₁
  have h₂ := copy_run (M := prog dir) (a := K.full) (b := K.scan) (t := K.tmp) (first := .cpS1)
    (second := .cpS2) (next := .cpU1) rfl rfl (by decide) (by decide) (by decide)
    (st r x0 [] u [] p.reverse [] [] [] []) false rfl
  have e₂ : update (st r x0 [] u [] p.reverse [] [] [] []) .scan (x0 ++ []) =
      st r x0 x0 u [] p.reverse [] [] [] [] := by funext k; cases k <;> simp [st]
  simp only [st] at h₂
  rw [show (update (st r x0 [] u [] p.reverse [] [] [] []) .scan (x0 ++ [])) = _ from e₂] at h₂
  have h₃ := copy_run (M := prog dir) (a := K.bound) (b := K.ctr) (t := K.tmp) (first := .cpU1)
    (second := .cpU2) (next := .inner) rfl rfl (by decide) (by decide) (by decide)
    (st r x0 x0 u [] p.reverse [] [] [] []) false rfl
  have e₃ : update (st r x0 x0 u [] p.reverse [] [] [] []) .ctr (u ++ []) =
      st r x0 x0 u u p.reverse [] [] [] [] := by funext k; cases k <;> simp [st]
  simp only [st] at h₃
  rw [show (update (st r x0 x0 u [] p.reverse [] [] [] []) .ctr (u ++ [])) = _ from e₃] at h₃
  obtain ⟨v₄, S₄, h₄, hS₄⟩ := inner_run dir r x0 u p x0 u false
  simp only [hss, Option.isSome_some, ↓reduceIte] at h₄
  rw [hS₄ ss hss] at h₄
  obtain ⟨v₅, S₅, h₅, hS₅⟩ := judge_run dir r x0 u p (u.drop (ss.count p)) v₄
  have hjd : decide ((u.drop (ss.count p)).isEmpty = dir) =
      (decide (u.length ≤ ss.count p) == dir) := by
    have : (u.drop (ss.count p)).isEmpty = decide (u.length ≤ ss.count p) := by
      rw [Bool.eq_iff_iff, List.isEmpty_iff, List.drop_eq_nil_iff, decide_eq_true_eq]
    rw [this]; cases dir <;> by_cases hc : u.length ≤ ss.count p <;> simp [hc]
  rw [hjd] at h₅ hS₅
  refine ⟨v₅, S₅, ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅ |>.mono ?_, hS₅⟩
  simp only [List.length_drop]
  omega

/-- The outer loop over the remaining frames `ts` of a sequence of frames `x0`. -/
private theorem outer_run (x0 u : List Bool) (ss : List (List Bool))
    (hss : undelimitBlocks x0 = some ss) : ∀ (ts : List (List Bool)) (v : Bool), ∃ v' S,
      RunLe (prog dir) ((ts.map delimit).flatten.length * (10 * x0.length + 3 * u.length + 12) + 1)
        ⟨some .outer, v, st (ts.map delimit).flatten x0 [] u [] [] [] [] [] []⟩
        ⟨some (if ts.all (fun p => decide (u.length ≤ ss.count p) == dir) then .yes else .no),
          v', S⟩
  | [], v => ⟨false, _, (Run.single rfl).le (by omega)⟩
  | p :: ts, v => by
    obtain ⟨v₁, S₁, h₁, hS₁⟩ := outer_frame dir x0 u p (ts.map delimit).flatten ss hss v
    simp only [List.map_cons, List.flatten_cons, List.all_cons]
    by_cases hok : (decide (u.length ≤ ss.count p) == dir) = true
    · simp only [hok, ↓reduceIte] at h₁
      rw [hS₁ hok] at h₁
      obtain ⟨v₂, S₂, h₂⟩ := outer_run x0 u ss hss ts v₁
      refine ⟨v₂, S₂, ?_⟩
      simp only [hok, Bool.true_and]
      refine (h₁.trans h₂).mono ?_
      simp only [List.length_append, length_delimit]
      nlinarith
    · simp only [hok, Bool.false_eq_true, ↓reduceIte] at h₁
      refine ⟨v₁, S₁, ?_⟩
      simp only [Bool.eq_false_iff.mpr hok, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine h₁.mono ?_
      simp only [List.length_append, length_delimit]
      nlinarith

/-- **Running time of the block-multiplicity machine.** Write
$\delta(s) = (\mathrm{true}, s_1, \dots, \mathrm{true}, s_k, \mathrm{false})$ for the
self-delimiting form of a bit string $s = (s_1, \dots, s_k)$ and $|u|$ for the length of a bit
string $u$. For a bit $d$ and bit strings $x$ and $u$, let $\chi_d(x, u)$ be $\mathrm{true}$ exactly
when $x = \delta(s_1) \cdots \delta(s_n)$ for some $n \ge 0$ and bit strings $s_1, \dots, s_n$ such
that, for every $i \in \{1, \dots, n\}$, the number $N_i$ of indices $j \in \{1, \dots, n\}$ with
$s_j = s_i$ satisfies $|u| \le N_i$ if $d = \mathrm{true}$ and $N_i < |u|$ if $d = \mathrm{false}$.
Started at the first label that copies the input, with internal state $\mathrm{false}$, $x$ on the
input stack, $u$ on the bound stack and every other stack empty, the block-multiplicity machine for
$d$ reaches, within $16 (|x| + |u| + 1)^2$ steps, a configuration at the accepting label if
$\chi_d(x, u) = \mathrm{true}$ and at the rejecting label otherwise.

Source: derived here. -/
theorem run (x u : List Bool) : ∃ v S, RunLe (prog dir) (16 * (x.length + u.length + 1) ^ 2)
    ⟨some .cpF1, false, st x [] [] u [] [] [] [] [] []⟩
    ⟨some (if countCheck dir x u then .yes else .no), v, S⟩ := by
  have h₀ := copy_run (M := prog dir) (a := K.src) (b := K.full) (t := K.tmp) (first := .cpF1)
    (second := .cpF2) (next := .outer) rfl rfl (by decide) (by decide) (by decide)
    (st x [] [] u [] [] [] [] [] []) false rfl
  have e₀ : update (st x [] [] u [] [] [] [] [] []) .full (x ++ []) =
      st x x [] u [] [] [] [] [] [] := by funext k; cases k <;> simp [st]
  simp only [st] at h₀
  rw [show (update (st x [] [] u [] [] [] [] [] []) .full (x ++ [])) = _ from e₀] at h₀
  cases hx : undelimitBlocks x with
  | some ss =>
    have hxs : x = (ss.map delimit).flatten :=
      Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hx
    obtain ⟨v, S, h₁⟩ := outer_run dir x u ss hx ss false
    rw [← hxs] at h₁
    refine ⟨v, S, ?_⟩
    simp only [countCheck, hx]
    refine (h₀.trans h₁).mono ?_
    nlinarith
  | none =>
    have hne : x ≠ [] := by rintro rfl; simp [undelimitBlocks, undelimitBlocksAux] at hx
    have hc : countCheck dir x u = false := by simp [countCheck, hx]
    rw [hc]
    obtain ⟨b, y, rfl⟩ := List.exists_cons_of_ne_nil hne
    have h₁ : RunLe (prog dir) 1 ⟨some .outer, false, st (b :: y) (b :: y) [] u [] [] [] [] [] []⟩
        ⟨some .readT, true, st (b :: y) (b :: y) [] u [] [] [] [] [] []⟩ :=
      (Run.single rfl).le le_rfl
    cases hu : undelimit (b :: y) with
    | none =>
      obtain ⟨v', S', h₂⟩ := FramedCNF.Block.run_none (M := prog dir) (self := .readT)
        (good := .cpS1) (bad := .no) (a := K.src) (b := K.tgt) rfl (by decide) id
        (fun _ => rfl) (b :: y) true (st (b :: y) (b :: y) [] u [] [] [] [] [] [])
        (by simp [st]) hu
      exact ⟨v', S', ((h₀.trans h₁).trans h₂).mono (by
        simp only [List.length_cons]
        nlinarith [Nat.zero_le (y.length * u.length), Nat.zero_le (y.length * y.length)])⟩
    | some pr =>
      obtain ⟨p, r⟩ := pr
      have he := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
      have h₂ := read_ok dir (self := .readT) (good := .cpS1) (bad := .no) rfl (by decide) p r
        true (st (b :: y) (b :: y) [] u [] [] [] [] [] []) he rfl
      have e₂ : update (update (st (b :: y) (b :: y) [] u [] [] [] [] [] []) .src r) .tgt
          p.reverse = st r (b :: y) [] u [] p.reverse [] [] [] [] := by
        funext k; cases k <;> simp [st]
      rw [e₂] at h₂
      have h₃ := copy_run (M := prog dir) (a := K.full) (b := K.scan) (t := K.tmp)
        (first := .cpS1) (second := .cpS2) (next := .cpU1) rfl rfl (by decide) (by decide)
        (by decide) (st r (b :: y) [] u [] p.reverse [] [] [] []) false rfl
      have e₃ : update (st r (b :: y) [] u [] p.reverse [] [] [] []) .scan ((b :: y) ++ []) =
          st r (b :: y) (b :: y) u [] p.reverse [] [] [] [] := by
        funext k; cases k <;> simp [st]
      simp only [st] at h₃
      rw [show (update (st r (b :: y) [] u [] p.reverse [] [] [] []) .scan ((b :: y) ++ [])) = _
        from e₃] at h₃
      have h₄ := copy_run (M := prog dir) (a := K.bound) (b := K.ctr) (t := K.tmp)
        (first := .cpU1) (second := .cpU2) (next := .inner) rfl rfl (by decide) (by decide)
        (by decide) (st r (b :: y) (b :: y) u [] p.reverse [] [] [] []) false rfl
      have e₄ : update (st r (b :: y) (b :: y) u [] p.reverse [] [] [] []) .ctr (u ++ []) =
          st r (b :: y) (b :: y) u u p.reverse [] [] [] [] := by
        funext k; cases k <;> simp [st]
      simp only [st] at h₄
      rw [show (update (st r (b :: y) (b :: y) u [] p.reverse [] [] [] []) .ctr (u ++ [])) = _
        from e₄] at h₄
      obtain ⟨v₅, S₅, h₅, -⟩ := inner_run dir r (b :: y) u p (b :: y) u false
      rw [hx] at h₅
      have hpl : p.length ≤ (b :: y).length := by
        rw [he, List.length_append, length_delimit]; omega
      refine ⟨v₅, S₅, ((((h₀.trans h₁).trans h₂).trans h₃).trans h₄).trans h₅ |>.mono ?_⟩
      simp only [List.length_cons] at hpl ⊢
      nlinarith

end Runs

/-- The machine as a component of the generic verifier host. -/
private def component (dir : Bool) : Host.Comp where
  K := K
  Γ := fun _ => Bool
  L := Lab
  prog := prog dir
  ks := [.src, .full, .scan, .bound, .ctr, .tgt, .cand, .pa, .pb, .tmp]
  ks_nodup := by decide
  mem_ks k := by cases k <;> decide

/-- **The block-multiplicity check takes polynomial time.** Write
$\delta(s) = (\mathrm{true}, s_1, \dots, \mathrm{true}, s_k, \mathrm{false})$ for the
self-delimiting form of a bit string $s = (s_1, \dots, s_k)$ and $|u|$ for the length of a bit
string $u$. For a bit $d$ and bit strings $x$ and $u$, let $\chi_d(x, u)$ be $\mathrm{true}$ exactly
when $x = \delta(s_1) \cdots \delta(s_n)$ for some $n \ge 0$ and bit strings $s_1, \dots, s_n$ such
that, for every $i \in \{1, \dots, n\}$, the number $N_i$ of indices $j \in \{1, \dots, n\}$ with
$s_j = s_i$ satisfies $|u| \le N_i$ if $d = \mathrm{true}$ and $N_i < |u|$ if $d = \mathrm{false}$.
For each bit $d$, the map $(x, u) \mapsto \chi_d(x, u)$, from pairs of bit strings to bits, is
polynomial-time computable with respect to the canonical bitstring encodings.

Source: derived here. -/
theorem isPolyTime_countCheck (dir : Bool) :
    ComplexityTheory.IsPolyTime fun q : List Bool × List Bool => countCheck dir q.1 q.2 := by
  apply Host.isPolyTime_verifier (c := component dir) (cX := K.src) (cW := K.bound) (gX := id)
    (gW := id) (start := Lab.cpF1) (yes := Lab.yes) (no := Lab.no) (countCheck dir)
    (Polynomial.C 16 * (Polynomial.X + 1) ^ 2) (fun h => by cases h) (fun h => by cases h) rfl rfl
  intro x w
  obtain ⟨v, S, hr⟩ := run dir x w
  have he : update (update (fun _ : K => ([] : List Bool)) K.src (x.map id)) K.bound
      (w.map id) = st x [] [] w [] [] [] [] [] [] := by
    funext k; cases k <;> simp [st]
  refine ⟨v, S, ?_⟩
  change RunLe (prog dir) _ ⟨_, _, update (update (fun _ : K => ([] : List Bool)) K.src
    (x.map id)) K.bound (w.map id)⟩ _
  rw [he]
  exact hr.mono (by simp)

end Cslib.Complexity.PolynomialEncoding.FrameCount
