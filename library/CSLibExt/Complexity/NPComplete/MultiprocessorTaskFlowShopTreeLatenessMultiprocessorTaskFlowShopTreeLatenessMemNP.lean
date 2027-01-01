/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLatenessDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.PartitionMembership
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListParts
import MathlibExt.Computability.TuringMachine.Composition
import Mathlib.Order.Fin.Basic

/-!
# `FMPT|tree; p_ij = 1|L_max` belongs to NP

`multiprocessorTaskFlowShopTreeLateness_mem_NP` uses a certificate containing start times
and the reachability relation on jobs. The verifier checks that reachability contains the arcs,
is transitive, and justifies every reachable pair by a final arc. Start times strictly increase
along arcs, so those justifications terminate. The tree test then checks the immediate
predecessors or successors in this relation. The lateness bound `C_j - d_j ≤ K` is checked as
`σ_js + d⁻_j + K⁻ < d⁺_j + K⁺` for every operation, with due dates and bound split into their
positive and negative parts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness

open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open UnitFlowShopPrecedenceMakespan (Prec PrecWellFormed UnitJobs)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTPrecedenceSchedule)

section Helpers

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-- A polynomial-time projection or lookup that respects decoding. -/
private structure Field (α β : Type) [BitstringEncoding α] [BitstringEncoding β] where
  read : α → β
  raw : List Bool → List Bool
  poly : IsPolyTime raw
  correct : ∀ {x a}, bitDecode x = some a → bitDecode (raw x) = some (read a)

/-- A polynomial-time test and its meaning on decoded inputs. -/
private structure Test (α : Type) [BitstringEncoding α] where
  spec : α → Prop
  raw : List Bool → Bool
  poly : IsPolyTime raw
  correct : ∀ {x a}, bitDecode x = some a → (raw x = true ↔ spec a)

private theorem poly_identity : IsPolyTime (id : List Bool → List Bool) := by
  have h : scan (fun (_ : Unit) b => ((), [b])) (fun _ => []) () = id := by
    funext x
    induction x with
    | nil => rfl
    | cons b x ih => exact congrArg (List.cons b) ih
  rw [← h]
  exact polyScan _ _ _

private def Field.left : Field (α × β) α :=
  ⟨Prod.fst, firstFrame, polyFirstFrame, fun h => (decode_pair_fields h).1⟩

private def Field.right : Field (α × β) β :=
  ⟨Prod.snd, afterFrame, polyAfterFrame, fun h => (decode_pair_fields h).2⟩

private def Field.comp (f : Field α β) (g : Field β γ) : Field α γ :=
  ⟨g.read ∘ f.read, g.raw ∘ f.raw, f.poly.comp g.poly, fun h => g.correct (f.correct h)⟩

private def Field.up (f : Field α β) : Field (α × γ) β :=
  Field.left.comp f

private def Field.constant (b : β) : Field α β :=
  ⟨fun _ => b, fun _ => bitEncode b, polyConst _, fun _ => bitDecode_bitEncode _⟩

private theorem decode_pack {x y : List Bool} {a : α} {b : β}
    (hx : bitDecode x = some a) (hy : bitDecode y = some b) :
    bitDecode (delimit x ++ y) = some (a, b) := by
  have hpair : bitDecode (α := α × β) (delimit x ++ y) =
      (match undelimit (delimit x ++ y) with
        | none => none
        | some (p, q) => match bitDecode (α := α) p, bitDecode (α := β) q with
          | some c, some d => some (c, d)
          | _, _ => none) := rfl
  rw [hpair, undelimit_delimit]
  simp [hx, hy]

private def Field.pair (f : Field α β) (g : Field α γ) : Field α (β × γ) :=
  ⟨fun a => (f.read a, g.read a), fun x => delimit (f.raw x) ++ g.raw x,
    polyPack f.poly g.poly, fun h => decode_pack (f.correct h) (g.correct h)⟩

private def Field.get (xs : Field α (List β)) (j : Field α ℕ) (d : β) : Field α β where
  read a := (xs.read a).getD (j.read a) d
  raw x := if frameLt (j.raw x) (xs.raw x) then frameAt (j.raw x) (xs.raw x) else bitEncode d
  poly := polyIte (polyFrameLt j.poly xs.poly) (polyFrameAt j.poly xs.poly) (polyConst _)
  correct h := by
    have hj : decodeNat (j.raw _) = j.read _ := Option.some.inj (j.correct h)
    rw [frameLt_decode (xs.correct h), hj]
    split
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      rw [List.getD_eq_getElem _ _ hlt]
      have he := frameAt_decode (xs.correct h) (j := j.raw _) (hj ▸ hlt)
      simpa only [hj] using he
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hlt)]
      exact bitDecode_bitEncode _

private def Field.tail (xs : Field α (List β)) : Field α (List β) where
  read a := (xs.read a).tail
  raw := afterFrame ∘ xs.raw
  poly := xs.poly.comp polyAfterFrame
  correct h := by
    have hd := xs.correct h
    cases he : xs.raw _ with
    | nil =>
      rw [he] at hd
      have h0 : xs.read _ = [] := (Option.some.inj hd).symm
      rw [Function.comp_apply, he, h0]
      rfl
    | cons b bs =>
      rw [he] at hd
      cases hu : undelimit (b :: bs) with
      | none =>
        rw [decode_list_none_of_undelimit_none (by simp) hu] at hd
        contradiction
      | some pr =>
        obtain ⟨p, r⟩ := pr
        have hr := (Cslib.CookLevin.undelimit_eq_some_iff _ _ _).mp hu
        rw [hr, decode_list_delimit] at hd
        rw [Function.comp_apply, he, hr, afterFrame_delimit]
        cases hp : bitDecode (α := β) p <;> cases ht : bitDecode (α := List β) r <;>
          simp_all
        simp [← hd]

private def Field.snoc (xs : Field α (List β)) (b : Field α β) : Field α (List β) where
  read a := xs.read a ++ [b.read a]
  raw x := xs.raw x ++ delimit (b.raw x)
  poly := polyAppend xs.poly (b.poly.comp polyDelimit)
  correct {x a} h := by
    have hd := xs.correct h
    change (undelimitBlocks (xs.raw x)).bind (List.mapM bitDecode) = some (xs.read a) at hd
    obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp hd
    change (undelimitBlocks (xs.raw x ++ delimit (b.raw x))).bind
      (List.mapM bitDecode) = some (xs.read a ++ [b.read a])
    rw [blocks_decode_sound hps]
    have he : (ps.map delimit).flatten ++ delimit (b.raw x) =
        ((ps ++ [b.raw x]).map delimit).flatten := by simp
    rw [he, undelimitBlocks_flatten_delimit]
    simp [List.mapM_append, hm, b.correct h]

private def Field.add (f g : Field α ℕ) : Field α ℕ where
  read a := f.read a + g.read a
  raw x := firstFrame (Partition.reduceToSubsetSum (delimit (f.raw x) ++ delimit (g.raw x)))
  poly := (polyPack f.poly (g.poly.comp polyDelimit)).comp
    (Partition.MembershipMachine.isPolyTime_reduceToSubsetSum.comp polyFirstFrame)
  correct {x a} h := by
    have h₁ : decodeNat (f.raw x) = f.read a := Option.some.inj (f.correct h)
    have h₂ : decodeNat (g.raw x) = g.read a := Option.some.inj (g.correct h)
    have hd : bitDecode (α := List ℕ) (delimit (f.raw x) ++ delimit (g.raw x)) =
        some [f.read a, g.read a] := by
      have e := undelimitBlocks_flatten_delimit [f.raw x, g.raw x]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil] at e
      rw [decode_list_nat, e]
      simp [h₁, h₂]
    simp only [Partition.reduceToSubsetSum, hd, Cslib.Complexity.Karp.encodeSS,
      firstFrame_delimit, List.sum_cons, List.sum_nil, add_zero]
    exact bitDecode_bitEncode _

private def Test.lt (f g : Field α ℕ) : Test α :=
  ⟨fun a => f.read a < g.read a, fun x => decide (decodeNat (f.raw x) < decodeNat (g.raw x)),
    polyNatLt f.poly g.poly, fun h => by
      rw [Option.some.inj (f.correct h : some (decodeNat _) = _),
        Option.some.inj (g.correct h : some (decodeNat _) = _), decide_eq_true_eq]⟩

private def Test.eq (f g : Field α ℕ) : Test α :=
  ⟨fun a => f.read a = g.read a, fun x => decide (decodeNat (f.raw x) = decodeNat (g.raw x)),
    polyNatEq f.poly g.poly, fun h => by
      rw [Option.some.inj (f.correct h : some (decodeNat _) = _),
        Option.some.inj (g.correct h : some (decodeNat _) = _), decide_eq_true_eq]⟩

private def Test.bit (f : Field α Bool) : Test α :=
  ⟨fun a => f.read a = true, fun x => (f.raw x).headD false, polyHead f.poly, fun h => by
    rw [bool_eq_of_decode (f.correct h)]
    rfl⟩

private def Test.inBounds (j : Field α ℕ) (xs : Field α (List β)) : Test α :=
  ⟨fun a => j.read a < (xs.read a).length, fun x => frameLt (j.raw x) (xs.raw x),
    polyFrameLt j.poly xs.poly, fun h => by
      rw [frameLt_decode (xs.correct h), Option.some.inj (j.correct h : some (decodeNat _) = _),
        decide_eq_true_eq]⟩

private def Test.count (xs : Field α (List β)) (n : Field α ℕ) : Test α :=
  ⟨fun a => (xs.read a).length = n.read a, fun x => frameCountEq (n.raw x) (xs.raw x),
    polyFrameCountEq n.poly xs.poly, fun h => by
      rw [frameCountEq_decode (xs.correct h),
        Option.some.inj (n.correct h : some (decodeNat _) = _), decide_eq_true_eq]⟩

private def Test.and (p q : Test α) : Test α :=
  ⟨fun a => p.spec a ∧ q.spec a, fun x => p.raw x && q.raw x,
    combine Bool.and p.poly q.poly, fun h => by rw [Bool.and_eq_true, p.correct h, q.correct h]⟩

private def Test.or (p q : Test α) : Test α :=
  ⟨fun a => p.spec a ∨ q.spec a, fun x => p.raw x || q.raw x,
    combine Bool.or p.poly q.poly, fun h => by rw [Bool.or_eq_true, p.correct h, q.correct h]⟩

private def Test.neg (p : Test α) : Test α :=
  ⟨fun a => ¬ p.spec a, fun x => !p.raw x, polyNotB p.poly, fun h => by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, p.correct h]⟩

private def Test.imp (p q : Test α) : Test α where
  spec a := p.spec a → q.spec a
  raw := (p.neg.or q).raw
  poly := (p.neg.or q).poly
  correct {x a} h := by
    classical
    have hpq := (p.neg.or q).correct h
    by_cases hp : p.spec a <;> simpa [Test.or, Test.neg, hp] using hpq

private def Test.all (xs : Field α (List β)) (p : Test (α × β)) : Test α where
  spec a := ∀ b ∈ xs.read a, p.spec (a, b)
  raw x := allF (fun c b => p.raw (delimit c ++ b)) x (xs.raw x)
  poly := polyAllF (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly) poly_identity xs.poly
  correct {x a} h := by
    classical
    rw [allF_decode (xs.correct h) (Q := fun b => decide (p.spec (a, b)))]
    · simp only [List.all_eq_true, decide_eq_true_eq]
    · intro b v hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq, p.correct (decode_pack h hb)]

private def Test.any (xs : Field α (List β)) (p : Test (α × β)) : Test α where
  spec a := ∃ b ∈ xs.read a, p.spec (a, b)
  raw x := anyF (fun c b => p.raw (delimit c ++ b)) x (xs.raw x)
  poly := polyAnyF (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame polyAfterFrame).comp p.poly) poly_identity xs.poly
  correct {x a} h := by
    classical
    rw [anyF_decode (xs.correct h) (Q := fun b => decide (p.spec (a, b)))]
    · simp only [List.any_eq_true, decide_eq_true_eq]
    · intro b v hb
      rw [Bool.eq_iff_iff, decide_eq_true_eq, p.correct (decode_pack h hb)]

omit [BitstringEncoding β] [BitstringEncoding γ] in
private theorem forall₂_iff_zip {r : β → γ → Prop} {xs : List β} {ys : List γ} :
    List.Forall₂ r xs ys ↔ xs.length = ys.length ∧ ∀ p ∈ xs.zip ys, r p.1 p.2 := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih => cases ys <;> simp [ih, List.forall₂_cons, and_left_comm]

private def Test.all₂ (xs : Field α (List β)) (ys : Field α (List γ))
    (p : Test (α × β × γ)) : Test α where
  spec a := List.Forall₂ (fun b c => p.spec (a, b, c)) (xs.read a) (ys.read a)
  raw x := all2 (fun c b d => p.raw (delimit c ++ (delimit b ++ d))) x (xs.raw x) (ys.raw x)
  poly := polyAll2 (by simpa [Function.comp_def] using
    (polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame)
      (polyAfterFrame.comp polyAfterFrame))).comp p.poly) poly_identity xs.poly ys.poly
  correct {x a} h := by
    classical
    rw [all2_decode (xs.correct h) (ys.correct h)
      (Q := fun b c => decide (p.spec (a, b, c)))]
    · simp [forall₂_iff_zip, List.all_eq_true]
    · intro br cr b c hb hc
      rw [Bool.eq_iff_iff, decide_eq_true_eq, p.correct (decode_pack h (decode_pack hb hc))]

private abbrev InstanceData := MultiprocessorTaskFlowShopTreeLatenessInstance

/-- The stage and job enumerations, the start-time matrix, and the reachability matrix. -/
private abbrev Certificate :=
  ((ℕ × List ℕ) × (ℕ × List ℕ)) × List (List ℕ) × List (List Bool)

private abbrev Input := InstanceData × Certificate

private def stages : Field Input (List (List ℕ)) :=
  Field.left.comp (Field.right.comp Field.left)

private def jobs : Field Input (List (List ℕ × ℕ × ℕ)) :=
  Field.left.comp (Field.right.comp (Field.right.comp Field.left))

private def arcs : Field Input (List (ℕ × ℕ)) :=
  Field.left.comp (Field.right.comp (Field.right.comp (Field.right.comp Field.left)))

private def limit : Field Input (ℕ × ℕ) :=
  Field.left.comp (Field.right.comp (Field.right.comp (Field.right.comp Field.right)))

private def stageDomain : Field Input (ℕ × List ℕ) :=
  Field.right.comp (Field.left.comp Field.left)

private def jobDomain : Field Input (ℕ × List ℕ) :=
  Field.right.comp (Field.left.comp Field.right)

private def stageIds : Field Input (List ℕ) := stageDomain.comp Field.right

private def jobIds : Field Input (List ℕ) := jobDomain.comp Field.right

private def machineSet (s : Field α ℕ) (e : Field α Input) : Field α (List ℕ) :=
  (e.comp stages).get s []

private def time (j s : Field α ℕ) (e : Field α Input) : Field α ℕ :=
  (((e.comp Field.right).comp (Field.right.comp Field.left)).get j []).get s 0

private def reach (j k : Field α ℕ) (e : Field α Input) : Test α :=
  Test.bit ((((e.comp Field.right).comp (Field.right.comp Field.right)).get j []).get k false)

private def listed (j k : Field α ℕ) (e : Field α Input) : Test α :=
  Test.any (e.comp arcs)
    ((Test.eq j.up (Field.right.comp Field.left)).and
      (Test.eq k.up (Field.right.comp Field.right)))

private def member (a : Field α ℕ) (xs : Field α (List ℕ)) : Test α :=
  Test.any xs (Test.eq a.up Field.right)

private def subset (xs ys : Field α (List ℕ)) : Test α :=
  Test.all xs (member Field.right ys.up)

private def domainCheck (d : Field α (ℕ × List ℕ)) (xs : Field α (List β)) : Test α :=
  let n := d.comp Field.left
  let is := d.comp Field.right
  (Test.count xs n).and ((Test.count is n).and
    ((Test.eq n (Field.constant 0)).or
      (Test.all₂ is (is.tail.snoc n)
        (Test.lt (Field.right.comp Field.left) (Field.right.comp Field.right)))))

private def stageCheck : Test Input :=
  (Test.inBounds (Field.constant 0) stages).and
    ((Test.all stages
      ((Test.inBounds (Field.constant 0) Field.right).and
        (Test.all Field.right (Test.lt Field.right
          (Field.left.comp (Field.left.comp (Field.left.comp Field.left))))))).and
      (Test.all stageIds (Test.all stageIds.up
        ((Test.eq Field.right.up Field.right).neg.imp
          ((subset (machineSet Field.right.up Field.left.up)
            (machineSet Field.right Field.left.up)).and
            (subset (machineSet Field.right Field.left.up)
              (machineSet Field.right.up Field.left.up))).neg))))

private def jobsCheck : Test Input :=
  (Test.inBounds (Field.constant 0) jobs).and (Test.all jobs
    ((Test.count (Field.right.comp Field.left) (stageDomain.up.comp Field.left)).and
      (Test.all (Field.right.comp Field.left) (Test.eq Field.right (Field.constant 1)))))

private def arcCheck : Test Input :=
  Test.all arcs
    (((Test.inBounds (Field.right.comp Field.left) jobs.up).and
      (Test.inBounds (Field.right.comp Field.right) jobs.up)).and
      (reach (Field.right.comp Field.left) (Field.right.comp Field.right) Field.left))

private def closureCheck : Test Input :=
  Test.all jobIds (Test.all jobIds.up
    (Test.all jobIds.up.up
      (((reach Field.right.up.up Field.right.up Field.left.up.up).and
        (reach Field.right.up Field.right Field.left.up.up)).imp
        (reach Field.right.up.up Field.right Field.left.up.up))))

private def justificationCheck : Test Input :=
  Test.all jobIds (Test.all jobIds.up
    ((reach Field.right.up Field.right Field.left.up).imp
      ((listed Field.right.up Field.right Field.left.up).or
        (Test.any jobIds.up.up
          ((reach Field.right.up.up Field.right Field.left.up.up).and
            (listed Field.right Field.right.up Field.left.up.up))))))

private def immediate (j k : Field α ℕ) (e : Field α Input) : Test α :=
  (reach j k e).and ((Test.any (e.comp jobIds)
    ((reach j.up Field.right e.up).and (reach Field.right k.up e.up))).neg)

private def treeCheck : Test Input :=
  Test.all jobIds (Test.all jobIds.up (Test.all jobIds.up.up
      (((immediate Field.right.up.up Field.right.up Field.left.up.up).and
        (immediate Field.right.up.up Field.right Field.left.up.up)).imp
        (Test.eq Field.right.up Field.right)))) |>.or
    (Test.all jobIds (Test.all jobIds.up (Test.all jobIds.up.up
      (((immediate Field.right.up Field.right.up.up Field.left.up.up).and
        (immediate Field.right Field.right.up.up Field.left.up.up)).imp
        (Test.eq Field.right.up Field.right)))))

private def timesCheck : Test Input :=
  let due := (jobs.up.up.get Field.right.up ([], 0, 0)).comp Field.right
  Test.all jobIds (Test.all stageIds.up
    (Test.lt (((time Field.right.up Field.right Field.left.up).add (due.comp Field.right)).add
        (limit.up.up.comp Field.right))
      ((due.comp Field.left).add (limit.up.up.comp Field.left))))

private def stageOrderCheck : Test Input :=
  Test.all jobIds (Test.all stageIds.up (Test.all stageIds.up.up
    ((Test.lt Field.right.up Field.right).imp
      (Test.lt (time Field.right.up.up Field.right.up Field.left.up.up)
        (time Field.right.up.up Field.right Field.left.up.up)))))

private def operationsCheck : Test Input :=
  Test.all jobIds (Test.all stageIds.up (Test.all jobIds.up.up (Test.all stageIds.up.up.up
    (let j := Field.right.up.up.up
     let s := Field.right.up.up
     let k := Field.right.up
     let t := Field.right
     let e := Field.left.up.up.up
     let jt := time j s e
     let kt := time k t e
     ((reach j k e).imp (Test.lt jt kt)).and
       ((((Test.eq j k).and (Test.eq s t)).neg.and
         (Test.any (machineSet s e) (member Field.right (machineSet t.up e.up)))).imp
         (Test.eq jt kt).neg)))))

private def check : Test Input :=
  (domainCheck stageDomain stages).and ((domainCheck jobDomain jobs).and
    (stageCheck.and (jobsCheck.and (arcCheck.and (closureCheck.and
      (justificationCheck.and (treeCheck.and (timesCheck.and
        (stageOrderCheck.and operationsCheck)))))))))

private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := InstanceData) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && check.raw (delimit q.1 ++ q.2)

private theorem poly_verify : IsPolyTime verify := by
  have hn := polyDecodable_nat
  have hln := polyDecodable_list hn
  have hnn := polyDecodable_prod hn hn
  have hi : PolyDecodable InstanceData :=
    polyDecodable_prod hn (polyDecodable_prod (polyDecodable_list hln)
      (polyDecodable_prod (polyDecodable_list (polyDecodable_prod hln hnn))
        (polyDecodable_prod (polyDecodable_list hnn) hnn)))
  have hd := polyDecodable_prod hn hln
  have hc : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_prod hd hd) (polyDecodable_prod
      (polyDecodable_list hln) (polyDecodable_list (polyDecodable_list polyDecodable_bool)))
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw))
    ((polyPack hx hw).comp check.poly)
  apply polyFromRaw h
  rintro ⟨x, w⟩
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

private theorem ascending_iff (a n : ℕ) (xs : List ℕ) :
    List.Forall₂ (· < ·) (a :: xs) (xs ++ [n]) ↔
      (a :: (xs ++ [n])).Pairwise (· < ·) := by
  induction xs generalizing a with
  | nil => simp [List.forall₂_cons]
  | cons b xs ih =>
    simp only [List.cons_append, List.forall₂_cons, ih]
    constructor
    · rintro ⟨hab, h⟩
      refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp h).1 y hy)
    · intro h
      obtain ⟨ha, hb⟩ := List.pairwise_cons.mp h
      exact ⟨ha b (by simp), hb⟩

private theorem pairwise_snoc_iff (xs : List ℕ) (n : ℕ) :
    (xs ++ [n]).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) ∧ ∀ a ∈ xs, a < n := by
  simp [List.pairwise_append]

private theorem domain_sound {xs : List ℕ} {n : ℕ}
    (hl : xs.length = n) (ho : n = 0 ∨ List.Forall₂ (· < ·) xs (xs.tail ++ [n])) :
    ∀ a, a ∈ xs ↔ a < n := by
  obtain rfl | hn := ho
  · have h : xs = [] := List.eq_nil_of_length_eq_zero hl
    simp [h]
  cases xs with
  | nil => simp at hn
  | cons x xs =>
    have h := (pairwise_snoc_iff (x :: xs) n).mp ((ascending_iff x n xs).mp hn)
    have hnd : (x :: xs).Nodup := h.1.imp fun hab => Nat.ne_of_lt hab
    have hsub : (x :: xs).toFinset ⊆ Finset.range n := by
      simpa only [Finset.subset_iff, List.mem_toFinset, Finset.mem_range] using h.2
    have he := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_range, List.toFinset_card_of_nodup hnd, hl])
    intro a
    simpa using (Finset.ext_iff.mp he a)

private theorem domain_complete (n : ℕ) :
    n = 0 ∨ List.Forall₂ (· < ·) (List.range n) ((List.range n).tail ++ [n]) := by
  cases h : List.range n with
  | nil => exact Or.inl (by simpa using congrArg List.length h)
  | cons a xs =>
    right
    apply (ascending_iff a n xs).mpr
    rw [← List.cons_append, ← h, pairwise_snoc_iff]
    exact ⟨List.pairwise_lt_range, fun j hj => List.mem_range.mp hj⟩

private def start (c : Certificate) (j s : ℕ) : ℕ :=
  (c.2.1.getD j []).getD s 0

private def related (c : Certificate) (j k : ℕ) : Prop :=
  (c.2.2.getD j []).getD k false = true

private def processors (i : InstanceData) (s : ℕ) : List ℕ :=
  i.2.1.getD s []

private def duePos (i : InstanceData) (j : ℕ) : ℕ :=
  (i.2.2.1.getD j ([], 0, 0)).2.1

private def dueNeg (i : InstanceData) (j : ℕ) : ℕ :=
  (i.2.2.1.getD j ([], 0, 0)).2.2

private def cover (i : InstanceData) (c : Certificate) (j k : ℕ) : Prop :=
  related c j k ∧ ¬ ∃ a < i.2.2.1.length, related c j a ∧ related c a k

/-- Decoded conditions used by the verifier. All index quantifiers are bounded by explicit lists. -/
private structure Checks (i : InstanceData) (c : Certificate) : Prop where
  stagesNonempty : 0 < i.2.1.length
  machines : ∀ m ∈ i.2.1, 0 < m.length ∧ ∀ p ∈ m, p < i.1
  distinct : ∀ s < i.2.1.length, ∀ t < i.2.1.length, s ≠ t →
    ¬ (processors i s ⊆ processors i t ∧ processors i t ⊆ processors i s)
  jobsNonempty : 0 < i.2.2.1.length
  unit : ∀ j ∈ i.2.2.1, j.1.length = i.2.1.length ∧ ∀ p ∈ j.1, p = 1
  arcsValid : ∀ a ∈ i.2.2.2.1, (a.1 < i.2.2.1.length ∧ a.2 < i.2.2.1.length) ∧ related c a.1 a.2
  transitive : ∀ j < i.2.2.1.length, ∀ k < i.2.2.1.length, ∀ a < i.2.2.1.length,
    (related c j k ∧ related c k a) → related c j a
  justified : ∀ j < i.2.2.1.length, ∀ k < i.2.2.1.length, related c j k →
    (j, k) ∈ i.2.2.2.1 ∨ ∃ a < i.2.2.1.length, related c j a ∧ (a, k) ∈ i.2.2.2.1
  tree : (∀ j < i.2.2.1.length, ∀ a < i.2.2.1.length, ∀ b < i.2.2.1.length,
    (cover i c j a ∧ cover i c j b) → a = b) ∨
    (∀ j < i.2.2.1.length, ∀ a < i.2.2.1.length, ∀ b < i.2.2.1.length,
      (cover i c a j ∧ cover i c b j) → a = b)
  times : ∀ j < i.2.2.1.length, ∀ s < i.2.1.length,
    start c j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1
  stageOrder : ∀ j < i.2.2.1.length, ∀ s < i.2.1.length, ∀ t < i.2.1.length,
    s < t → start c j s < start c j t
  operations : ∀ j < i.2.2.1.length, ∀ s < i.2.1.length, ∀ k < i.2.2.1.length,
    ∀ t < i.2.1.length, (related c j k → start c j s < start c k t) ∧
      (¬ (j = k ∧ s = t) ∧ (∃ p ∈ processors i s, p ∈ processors i t) →
        start c j s ≠ start c k t)

private theorem pair_mem_iff {l : List (ℕ × ℕ)} {j k : ℕ} :
    (∃ a ∈ l, j = a.1 ∧ k = a.2) ↔ (j, k) ∈ l := by
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
    exact h
  · exact fun h => ⟨_, h, rfl, rfl⟩

private theorem mem_of_eq_iff {xs : List ℕ} {a : ℕ} :
    (∃ b ∈ xs, a = b) ↔ a ∈ xs := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact hb
  · intro h
    exact ⟨a, h, rfl⟩

set_option maxHeartbeats 1000000 in
-- The verifier specification unfolds into a large conjunction of nested list checks.
private theorem check_iff (i : InstanceData) (c : Certificate) :
    check.spec (i, c) ↔
      (i.2.1.length = c.1.1.1 ∧ c.1.1.2.length = c.1.1.1 ∧
        (c.1.1.1 = 0 ∨ List.Forall₂ (· < ·) c.1.1.2 (c.1.1.2.tail ++ [c.1.1.1]))) ∧
      (i.2.2.1.length = c.1.2.1 ∧ c.1.2.2.length = c.1.2.1 ∧
        (c.1.2.1 = 0 ∨ List.Forall₂ (· < ·) c.1.2.2 (c.1.2.2.tail ++ [c.1.2.1]))) ∧
      Checks i c := by
  have reduce (hs : i.2.1.length = c.1.1.1) (hj : i.2.2.1.length = c.1.2.1)
      (hsm : ∀ s, s ∈ c.1.1.2 ↔ s < i.2.1.length)
      (hjm : ∀ j, j ∈ c.1.2.2 ↔ j < i.2.2.1.length) :
      (stageCheck.and (jobsCheck.and (arcCheck.and (closureCheck.and
        (justificationCheck.and (treeCheck.and (timesCheck.and
          (stageOrderCheck.and operationsCheck)))))))).spec (i, c) ↔ Checks i c := by
    dsimp only [stageCheck, jobsCheck, arcCheck, closureCheck, justificationCheck, treeCheck,
      timesCheck, stageOrderCheck, operationsCheck, Test.and, Test.or, Test.neg, Test.imp,
      Test.inBounds, Test.all, Test.any, Test.eq, Test.lt, Test.count, Test.bit, listed, immediate,
      Field.add,
      machineSet, subset, member, time, reach, limit, stageIds, jobIds, stageDomain, jobDomain,
      stages, jobs, arcs, Field.up, Field.comp, Field.left, Field.right, Field.get, Field.constant,
      Function.comp_apply]
    simp only [← hs, hsm, hjm, pair_mem_iff, mem_of_eq_iff]
    constructor
    · rintro ⟨⟨h0, hm, hd⟩, ⟨hjn, hunit⟩, ha, htr, hjus, htree, ht, hst, hop⟩
      exact ⟨h0, hm, hd, hjn, hunit, ha, htr, hjus, htree, ht, hst, hop⟩
    · rintro ⟨h0, hm, hd, hjn, hunit, ha, htr, hjus, htree, ht, hst, hop⟩
      exact ⟨⟨h0, hm, hd⟩, ⟨hjn, hunit⟩, ha, htr, hjus, htree, ht, hst, hop⟩
  dsimp only [check, domainCheck, Test.and, Test.or, Test.count, Test.eq, Test.all₂, Test.lt,
    Field.comp, Field.left, Field.right, Field.tail, Field.snoc, Field.constant,
    stageDomain, jobDomain, stages, jobs, Function.comp_apply]
  apply and_congr_right
  rintro ⟨hs, hsl, hso⟩
  apply and_congr_right
  rintro ⟨hj, hjl, hjo⟩
  exact reduce hs hj (fun s => hs ▸ domain_sound hsl hso s)
    (fun j => hj ▸ domain_sound hjl hjo j)

private theorem reach_exact {i : InstanceData} {c : Certificate} (h : Checks i c)
    (j k : Fin i.2.2.1.length) :
    related c j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
  have harc {a b : Fin i.2.2.1.length} (hab : Prec i.2.2.2.1 a b) : related c a b :=
    (h.arcsValid _ hab).2
  constructor
  · have back (n : ℕ) : ∀ k : Fin i.2.2.1.length, start c k 0 = n →
        related c j k → Relation.TransGen (Prec i.2.2.2.1) j k := by
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro k hk hjk
        rcases h.justified j j.isLt k k.isLt hjk with ha | ⟨a, ha, hja, hak⟩
        · exact Relation.TransGen.single ha
        · have hlt := (h.operations a ha 0 h.stagesNonempty k k.isLt 0 h.stagesNonempty).1
            (harc (a := ⟨a, ha⟩) (b := k) hak)
          exact (ih (start c a 0) (hk ▸ hlt) ⟨a, ha⟩ rfl hja).tail hak
    exact back _ k rfl
  · intro hjk
    induction hjk with
    | single ha => exact harc ha
    | @tail a b _ hab ih =>
      exact h.transitive j j.isLt a a.isLt b b.isLt ⟨ih, harc hab⟩

private theorem cover_exact {i : InstanceData} {c : Certificate} (h : Checks i c)
    (j k : Fin i.2.2.1.length) :
    cover i c j k ↔ ImmediatePredecessor i.2.2.2.1 j k := by
  unfold cover ImmediatePredecessor
  rw [reach_exact h j k]
  apply and_congr_right
  intro _
  constructor
  · intro hc a ha
    exact hc ⟨a, a.isLt, (reach_exact h j a).mpr ha.1, (reach_exact h a k).mpr ha.2⟩
  · rintro hc ⟨a, ha, hja, hak⟩
    exact hc ⟨a, ha⟩ ⟨(reach_exact h j ⟨a, ha⟩).mp hja, (reach_exact h ⟨a, ha⟩ k).mp hak⟩

private theorem tree_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    IsTreePrecedence i.2.2.1.length i.2.2.2.1 := by
  rcases h.tree with ht | ht
  · exact Or.inl fun j a b ha hb => Fin.ext (ht j j.isLt a a.isLt b b.isLt
      ⟨(cover_exact h j a).mpr ha, (cover_exact h j b).mpr hb⟩)
  · exact Or.inr fun j a b ha hb => Fin.ext (ht j j.isLt a a.isLt b b.isLt
      ⟨(cover_exact h a j).mpr ha, (cover_exact h b j).mpr hb⟩)

private theorem processors_eq_get {i : InstanceData} (j : Fin i.2.1.length) :
    processors i j = i.2.1.get j :=
  List.getD_eq_getElem _ _ j.isLt

private theorem dueDate_eq {i : InstanceData} (j : Fin i.2.2.1.length) :
    dueDate i j = (duePos i j : ℤ) - (dueNeg i j : ℤ) := by
  unfold dueDate duePos dueNeg
  rw [List.getD_eq_getElem _ _ j.isLt]
  rfl

private theorem disjoint_unit (a b : ℕ) :
    Disjoint (Finset.Ico a (a + 1)) (Finset.Ico b (b + 1)) ↔ a ≠ b := by
  have eq_singleton (x : ℕ) : Finset.Ico x (x + 1) = {x} := by
    ext y
    simp only [Finset.mem_Ico, Finset.mem_singleton]
    omega
  simp [eq_singleton]

private theorem completion_le_iff {n r : ℕ} (σ : Fin n → Fin r → ℕ) (j : Fin n) (b : ℕ) :
    completionTime (fun _ _ => 1) σ j ≤ b ↔ ∀ s, σ j s < b := by
  simp only [completionTime, Finset.sup_le_iff, Finset.mem_univ, forall_const]
  exact forall_congr' fun _ => by omega

private abbrev Starts (i : InstanceData) := Fin i.2.2.1.length → Fin i.2.1.length → ℕ

private theorem lateness_iff {i : InstanceData} (σ : Starts i) (hpos : 0 < i.2.1.length)
    (j : Fin i.2.2.1.length) :
    (completionTime (fun _ _ => 1) σ j : ℤ) - dueDate i j ≤ bound i ↔
      ∀ s, σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1 := by
  rw [dueDate_eq j]
  unfold bound
  constructor
  · intro h s
    have hC := (completion_le_iff σ j (completionTime (fun _ _ => 1) σ j)).mp le_rfl s
    omega
  · intro h
    have hle : completionTime (fun _ _ => 1) σ j ≤
        duePos i j + i.2.2.2.2.1 - dueNeg i j - i.2.2.2.2.2 :=
      (completion_le_iff σ j _).mpr fun s => by
        have := h s
        omega
    have := h ⟨0, hpos⟩
    omega

private theorem subset_finset_iff (a b : List ℕ) :
    (a ⊆ b ∧ b ⊆ a) ↔ a.toFinset = b.toFinset := by
  constructor
  · rintro ⟨hab, hba⟩
    ext p
    simpa only [List.mem_toFinset] using
      show p ∈ a ↔ p ∈ b from ⟨fun hp => hab hp, fun hp => hba hp⟩
  · intro h
    have hm (p : ℕ) : p ∈ a ↔ p ∈ b := by
      simpa only [List.mem_toFinset] using
        show p ∈ a.toFinset ↔ p ∈ b.toFinset by rw [h]
    exact ⟨fun _ hp => (hm _).mp hp, fun _ hp => (hm _).mpr hp⟩

private theorem wf_sound {i : InstanceData} {c : Certificate} (h : Checks i c) : WellFormed i := by
  refine ⟨List.ne_nil_of_length_pos h.jobsNonempty,
    ⟨List.ne_nil_of_length_pos h.stagesNonempty, fun m hm => (h.machines m hm).2, ?_⟩,
    fun m hm => List.ne_nil_of_length_pos (h.machines m hm).1, ?_, ⟨?_, ?_⟩, tree_sound h⟩
  · apply List.nodup_iff_injective_get.mpr
    intro s t he
    have hs : s.val < i.2.1.length := by simpa using s.isLt
    have ht : t.val < i.2.1.length := by simpa using t.isLt
    apply Fin.ext
    by_contra hn
    apply h.distinct s hs t ht hn
    apply (subset_finset_iff _ _).mpr
    rw [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩]
    simpa using he
  · intro j hj
    obtain ⟨job, hjob, rfl⟩ := List.mem_map.mp hj
    exact h.unit job hjob
  · exact fun a ha => (h.arcsValid a ha).1
  · intro j hj
    exact (Nat.lt_irrefl _)
      ((h.operations j j.isLt 0 h.stagesNonempty j j.isLt 0 h.stagesNonempty).1
        ((reach_exact h j j).mpr hj))

private theorem schedule_sound {i : InstanceData} {c : Certificate} (h : Checks i c) :
    MultiprocessorTaskFlowShopTreeLatenessFeasible i := by
  let σ : Fin i.2.2.1.length → Fin i.2.1.length → ℕ := fun j s => start c j s
  refine ⟨σ, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j s hs
    exact h.stageOrder j j.isLt s s.isLt (s.val + 1) hs (Nat.lt_succ_self _)
  · intro j s k t hne hshare
    apply (disjoint_unit _ _).mpr
    apply (h.operations j j.isLt s s.isLt k k.isLt t t.isLt).2
    exact ⟨fun ⟨hj, hs⟩ => hne (Prod.ext (Fin.ext hj) (Fin.ext hs)),
      by simpa only [processors_eq_get s, processors_eq_get t] using hshare⟩
  · intro j k he t
    apply (completion_le_iff σ j _).mpr
    intro s
    exact (h.operations j j.isLt s s.isLt k k.isLt t t.isLt).1
      (h.arcsValid (j, k) he).2
  · intro j
    exact (lateness_iff σ h.stagesNonempty j).mpr fun s => h.times j j.isLt s s.isLt

open Classical in
private noncomputable def certificate (i : InstanceData) (σ : Starts i) : Certificate :=
  (((i.2.1.length, List.range i.2.1.length), (i.2.2.1.length, List.range i.2.2.1.length)),
    List.ofFn fun j => List.ofFn (σ j),
    List.ofFn fun (j : Fin i.2.2.1.length) =>
      List.ofFn fun (k : Fin i.2.2.1.length) => decide (Relation.TransGen (Prec i.2.2.2.1) j k))

private theorem start_certificate {i : InstanceData} (σ : Starts i)
    (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) :
    start (certificate i σ) j s = σ j s := by
  simp [start, certificate, j.isLt, s.isLt]

private theorem related_certificate {i : InstanceData} (σ : Starts i)
    (j k : Fin i.2.2.1.length) :
    related (certificate i σ) j k ↔ Relation.TransGen (Prec i.2.2.2.1) j k := by
  classical
  simp [related, certificate, j.isLt, k.isLt]

private theorem cover_certificate {i : InstanceData} (σ : Starts i)
    (j k : Fin i.2.2.1.length) :
    cover i (certificate i σ) j k ↔ ImmediatePredecessor i.2.2.2.1 j k := by
  unfold cover ImmediatePredecessor
  rw [related_certificate σ j k]
  apply and_congr_right
  intro _
  constructor
  · intro hc a ha
    exact hc ⟨a, a.isLt, (related_certificate σ j a).mpr ha.1,
      (related_certificate σ a k).mpr ha.2⟩
  · rintro hc ⟨a, ha, hja, hak⟩
    exact hc ⟨a, ha⟩ ⟨(related_certificate σ j ⟨a, ha⟩).mp hja,
      (related_certificate σ ⟨a, ha⟩ k).mp hak⟩

private theorem strictMono_fin {n : ℕ} {f : Fin n → ℕ}
    (h : ∀ (s : Fin n) (hs : s.val + 1 < n), f s < f ⟨s.val + 1, hs⟩) :
    StrictMono f := by
  cases n with
  | zero => exact fun {s} => Fin.elim0 s
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr fun s => h s.castSucc s.succ.isLt

private theorem checks_complete {i : InstanceData} (hw : WellFormed i) (σ : Starts i)
    (hσ : IsMPTPrecedenceSchedule i.2.1 i.2.2.2.1 σ)
    (hb : ∀ (j : Fin i.2.2.1.length) (s : Fin i.2.1.length),
      σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1) :
    Checks i (certificate i σ) := by
  obtain ⟨hjne, ⟨hstage, hm, hnd⟩, hne, hunit, hprec, htree⟩ := hw
  have hpos : 0 < i.2.1.length := List.length_pos_iff_ne_nil.mpr hstage
  have ordered {j k : Fin i.2.2.1.length} (h : Relation.TransGen (Prec i.2.2.2.1) j k)
      (s t : Fin i.2.1.length) : σ j s < σ k t := by
    induction h generalizing t with
    | single he => exact (completion_le_iff σ _ _).mp (hσ.2 _ _ he t) s
    | tail _ he ih =>
      exact (ih ⟨0, hpos⟩).trans
        ((completion_le_iff σ _ _).mp (hσ.2 _ _ he t) ⟨0, hpos⟩)
  refine ⟨hpos, fun m hm' => ⟨List.length_pos_iff_ne_nil.mpr (hne m hm'), hm m hm'⟩,
    ?_, List.length_pos_iff_ne_nil.mpr hjne, fun j hj => hunit j.1 (List.mem_map_of_mem hj),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst hsub
    have he := (subset_finset_iff _ _).mp hsub
    rw [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩] at he
    have hf := List.nodup_iff_injective_get.mp hnd
      (a₁ := ⟨s, by simpa using hs⟩) (a₂ := ⟨t, by simpa using ht⟩) (by simpa using he)
    exact hst (congrArg Fin.val hf)
  · intro a ha
    obtain ⟨hj, hk⟩ := hprec.1 a ha
    exact ⟨⟨hj, hk⟩, (related_certificate σ ⟨a.1, hj⟩ ⟨a.2, hk⟩).mpr (.single ha)⟩
  · intro j hj k hk a ha h
    exact (related_certificate σ ⟨j, hj⟩ ⟨a, ha⟩).mpr
      (((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h.1).trans
        ((related_certificate σ ⟨k, hk⟩ ⟨a, ha⟩).mp h.2))
  · intro j hj k hk h
    have split_path {a b : Fin i.2.2.1.length}
        (hp : Relation.TransGen (Prec i.2.2.2.1) a b) :
        Prec i.2.2.2.1 a b ∨ ∃ z, Relation.TransGen (Prec i.2.2.2.1) a z ∧
          Prec i.2.2.2.1 z b := by
      cases hp with
      | single he => exact Or.inl he
      | tail hpath he => exact Or.inr ⟨_, hpath, he⟩
    rcases split_path ((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h) with
      hArc | ⟨a, hPath, hArc⟩
    · exact Or.inl hArc
    · exact Or.inr ⟨a, a.isLt, (related_certificate σ ⟨j, hj⟩ a).mpr hPath, hArc⟩
  · rcases htree with ht | ht
    · left
      intro j hj a ha b hb' h
      exact congrArg Fin.val (ht ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb'⟩
        ((cover_certificate σ ⟨j, hj⟩ ⟨a, ha⟩).mp h.1)
        ((cover_certificate σ ⟨j, hj⟩ ⟨b, hb'⟩).mp h.2))
    · right
      intro j hj a ha b hb' h
      exact congrArg Fin.val (ht ⟨j, hj⟩ ⟨a, ha⟩ ⟨b, hb'⟩
        ((cover_certificate σ ⟨a, ha⟩ ⟨j, hj⟩).mp h.1)
        ((cover_certificate σ ⟨b, hb'⟩ ⟨j, hj⟩).mp h.2))
  · intro j hj s hs
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩]
    exact hb ⟨j, hj⟩ ⟨s, hs⟩
  · intro j hj s hs t ht hst
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩, start_certificate σ ⟨j, hj⟩ ⟨t, ht⟩]
    have hmono : StrictMono (σ ⟨j, hj⟩) :=
      strictMono_fin fun s hs => hσ.1.1 _ s hs
    exact hmono hst
  · intro j hj s hs k hk t ht
    rw [start_certificate σ ⟨j, hj⟩ ⟨s, hs⟩, start_certificate σ ⟨k, hk⟩ ⟨t, ht⟩]
    refine ⟨fun h => ordered ((related_certificate σ ⟨j, hj⟩ ⟨k, hk⟩).mp h) _ _, ?_⟩
    rintro ⟨hne', hshare⟩
    apply (disjoint_unit _ _).mp
    apply hσ.1.2
    · intro he
      exact hne' ⟨congrArg (fun p => p.1.val) he, congrArg (fun p => p.2.val) he⟩
    · simpa only [processors_eq_get ⟨s, hs⟩, processors_eq_get ⟨t, ht⟩] using hshare

private theorem encode_pair_length (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + (bitEncode b).length + 1 := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  simp only [List.length_append, length_delimit]
  omega

private theorem encode_list_length_le (xs : List α) (b : ℕ)
    (h : ∀ a ∈ xs, (bitEncode a).length ≤ b) :
    (bitEncode xs).length ≤ xs.length * (2 * b + 1) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change (delimit (bitEncode x) ++ bitEncode xs).length ≤ (xs.length + 1) * (2 * b + 1)
    have hx := h x List.mem_cons_self
    have ht := ih fun a ha => h a (List.mem_cons_of_mem x ha)
    simp only [List.length_append, length_delimit, Nat.add_mul, Nat.one_mul]
    omega

private theorem size_decode (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le _

private theorem job_due_size (q : List Bool) (e : List ℕ × ℕ × ℕ)
    (hq : bitDecode q = some e) : e.2.1.size - 1 ≤ q.length := by
  obtain ⟨l, d₁, d₂⟩ := e
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hq
  obtain ⟨u, v, rfl, hu, -⟩ := decoded_pair_parts hr
  have he : decodeNat u = d₁ := Option.some.inj hu
  have hs := size_decode u
  rw [he] at hs
  simp only [List.length_append, length_delimit]
  omega

private theorem instance_bounds {x : List Bool} {i : InstanceData} (hx : bitDecode x = some i) :
    i.2.1.length ≤ x.length ∧ i.2.2.1.length ≤ x.length ∧
      (∀ e ∈ i.2.2.1, e.2.1.size ≤ x.length + 1) ∧ i.2.2.2.2.1.size ≤ x.length + 1 := by
  obtain ⟨m, μ, jobs, A, K₁, K₂⟩ := i
  obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
  obtain ⟨s, t, rfl, hs, ht⟩ := decoded_pair_parts hr
  obtain ⟨j, u, rfl, hj, hu⟩ := decoded_pair_parts ht
  obtain ⟨a, k, rfl, -, hk⟩ := decoded_pair_parts hu
  obtain ⟨k₁, k₂, rfl, hk₁, -⟩ := decoded_pair_parts hk
  have hs' := decoded_list_length_le hs
  have hj' := decoded_list_length_le hj
  have hsum := sum_le_of_decode _ job_due_size hj
  have he : decodeNat k₁ = K₁ := Option.some.inj hk₁
  have hK := size_decode k₁
  rw [he] at hK
  simp only [List.length_append, length_delimit]
  refine ⟨by omega, by omega, fun e he' => ?_, by omega⟩
  have h := List.le_sum_of_mem
    (List.mem_map_of_mem (f := fun e : List ℕ × ℕ × ℕ => e.2.1.size - 1) he')
  omega

/-- Each domain has one bounded binary number per index. Each matrix has at most one
entry per pair of indices, and each entry occupies at most the input length plus one bits. -/
private noncomputable def witnessBound : Polynomial ℕ :=
  let b := Polynomial.X + 2
  let row := b * (2 * b + 1)
  6 * (2 * b + 1 + row) + 3 * (b * (2 * row + 1)) + 4

private theorem certificate_length {x : List Bool} {i : InstanceData} (hx : bitDecode x = some i)
    (σ : Starts i) (hb : ∀ (j : Fin i.2.2.1.length) (s : Fin i.2.1.length),
      σ j s + dueNeg i j + i.2.2.2.2.2 < duePos i j + i.2.2.2.2.1) :
    (bitEncode (certificate i σ)).length ≤ witnessBound.eval x.length := by
  obtain ⟨hs, hj, hd, hk⟩ := instance_bounds hx
  let b := x.length + 2
  have hstart (j : Fin i.2.2.1.length) (s : Fin i.2.1.length) : (σ j s).size ≤ b := by
    have hdj : (duePos i j).size ≤ x.length + 1 := by
      unfold duePos
      rw [List.getD_eq_getElem _ _ j.isLt]
      exact hd _ (List.getElem_mem j.isLt)
    have h₁ := Nat.size_le.mp hdj
    have h₂ := Nat.size_le.mp hk
    have h₃ := hb j s
    apply Nat.size_le.mpr
    change σ j s < 2 ^ (x.length + 1 + 1)
    rw [pow_succ]
    omega
  let row := b * (2 * b + 1)
  have hs' : i.2.1.length ≤ b := by omega
  have hj' : i.2.2.1.length ≤ b := by omega
  have domainBound (n : ℕ) (hn : n ≤ b) :
      (bitEncode (n, List.range n)).length ≤ 2 * b + 1 + row := by
    have hsize : n.size ≤ b := (Nat.size_le.mpr (Nat.lt_two_pow_self : n < 2 ^ n)).trans hn
    have hrow : (bitEncode (List.range n)).length ≤ row := by
      refine (encode_list_length_le _ b (fun a ha => ?_)).trans ?_
      · rw [BinaryNatEncoding.length_bitEncode]
        exact (Nat.size_le_size (List.mem_range.mp ha).le).trans hsize
      · simpa [row] using Nat.mul_le_mul_right (2 * b + 1) hn
    rw [encode_pair_length, BinaryNatEncoding.length_bitEncode]
    omega
  have timeRow (j : Fin i.2.2.1.length) : (bitEncode (List.ofFn (σ j))).length ≤ row := by
    refine (encode_list_length_le _ b (fun a ha => ?_)).trans ?_
    · obtain ⟨s, rfl⟩ := List.mem_ofFn.mp ha
      rw [BinaryNatEncoding.length_bitEncode]
      exact hstart j s
    · simpa [row] using Nat.mul_le_mul_right (2 * b + 1) hs'
  have boolRow (f : Fin i.2.2.1.length → Bool) :
      (bitEncode (List.ofFn f)).length ≤ row := by
    refine (encode_list_length_le _ b (fun a _ => ?_)).trans ?_
    · change 1 ≤ b
      omega
    · simpa [row] using Nat.mul_le_mul_right (2 * b + 1) hj'
  have matrixBound {δ : Type} [BitstringEncoding δ]
      (f : Fin i.2.2.1.length → List δ)
      (hf : ∀ j, (bitEncode (f j)).length ≤ row) :
      (bitEncode (List.ofFn f)).length ≤ b * (2 * row + 1) := by
    refine (encode_list_length_le _ row (fun a ha => ?_)).trans ?_
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hf j
    · simpa using Nat.mul_le_mul_right (2 * row + 1) hj'
  have ht := matrixBound (fun j => List.ofFn (σ j)) timeRow
  classical
  have hr := matrixBound (fun j =>
    List.ofFn fun k => decide (Relation.TransGen (Prec i.2.2.2.1) j k)) (fun j => boolRow _)
  have hsd := domainBound _ hs'
  have hjd := domainBound _ hj'
  simp only [certificate, witnessBound, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  change _ ≤ 6 * (2 * b + 1 + row) + 3 * (b * (2 * row + 1)) + 4
  rw [encode_pair_length,
    encode_pair_length (i.2.1.length, List.range i.2.1.length)
      (i.2.2.1.length, List.range i.2.2.1.length),
    encode_pair_length (List.ofFn fun j => List.ofFn (σ j)) (List.ofFn fun j =>
      List.ofFn fun k => decide (Relation.TransGen (Prec i.2.2.2.1) j k))]
  omega

private theorem verify_decoded {x w : List Bool} {i : InstanceData} {c : Certificate}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) ↔ check.spec (i, c) := by
  simpa [verify, hx, hw] using check.correct (decode_pack hx hw)

end Helpers

/-- **`FMPT|tree; p_ij = 1|L_max` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopTreeLateness_mem_NP :
    multiprocessorTaskFlowShopTreeLatenessDec ∈ Cslib.Complexity.NP
    := by
  classical
  refine ⟨witnessBound, verify, poly_verify, fun x => ?_⟩
  cases hx : BitstringEncoding.bitDecode (α := InstanceData) x with
  | none => simp [multiprocessorTaskFlowShopTreeLatenessDec, verify, hx]
  | some i =>
    simp only [multiprocessorTaskFlowShopTreeLatenessDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, σ, hσ, hl⟩
      have hb := fun j => (lateness_iff σ
        (List.length_pos_iff_ne_nil.mpr hw.2.1.1) j).mp (hl j)
      let c := certificate i σ
      refine ⟨BitstringEncoding.bitEncode c, certificate_length hx σ hb, ?_⟩
      apply (verify_decoded hx (BitstringEncoding.bitDecode_bitEncode c)).mpr
      apply (check_iff i c).mpr
      exact ⟨⟨rfl, List.length_range, domain_complete _⟩,
        ⟨rfl, List.length_range, domain_complete _⟩, checks_complete hw σ hσ hb⟩
    · rintro ⟨w, -, hv⟩
      cases hw : BitstringEncoding.bitDecode (α := Certificate) w with
      | none => simp [verify, hw] at hv
      | some c =>
        have h := ((check_iff i c).mp ((verify_decoded hx hw).mp hv)).2.2
        exact ⟨wf_sound h, schedule_sound h⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopTreeLateness
