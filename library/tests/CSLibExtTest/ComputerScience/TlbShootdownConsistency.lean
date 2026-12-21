/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.ComputerScience.TlbShootdownConsistency

/-!
# Tests for consistency of translation lookaside buffers under shootdown

Concrete two-core instance with 12 offset bits: translation misses cache mappings and hits
reuse them, a write to a read-only page faults with protection, shootdown invalidates one
pair while preserving another, and context switches flush or keep one core's TLB. Each
reachable state satisfies agreement, translating through a running slice equals mapping
the table walk, and a kept TLB is ignored after switching to another identifier.
-/

namespace CSLibExtTest.ComputerScience.TlbShootdownConsistency

open Cslib.Semantics.PagedAddressTranslation

def testEntryAt (addr : Nat) : PageTableEntry :=
  if addr = 0 then ⟨true, true, ⟨100, fun _ => true⟩⟩
  else if addr = 8 then ⟨true, true, ⟨200, fun | .read => true | _ => false⟩⟩
  else ⟨false, false, ⟨0, fun _ => false⟩⟩

def testTable : PageTable := ⟨0, 8, by decide, testEntryAt⟩

def testEntryAt1 (addr : Nat) : PageTableEntry :=
  if addr = 0 then ⟨true, true, ⟨100, fun _ => true⟩⟩
  else if addr = 8 then ⟨true, true, ⟨300, fun _ => true⟩⟩
  else ⟨false, false, ⟨0, fun _ => false⟩⟩

def testTable1 : PageTable := ⟨0, 8, by decide, testEntryAt1⟩

def testTables : Asid → PageTable := fun a => if a = 1 then testTable1 else testTable

def s0 : System 2 := ⟨testTables, fun _ => fun _ => none, fun _ => 0⟩

def core0 : Fin 2 := ⟨0, by decide⟩

def core1 : Fin 2 := ⟨1, by decide⟩

theorem reach0 : Reachable 12 s0 := Reachable.initial s0 (fun _ => rfl)

example : s0.Agrees := (tlb_shootdown_consistency reach0).1

example : (translate (s0.tables (s0.running core0)) (s0.slice core0) 12 .read 123).1 =
    .ok (100 * pageSize 12 + offset 12 123) := rfl

example : (translate (s0.tables (s0.running core0)) (s0.slice core0) 12 .write 4146).1 =
    .error .protection := rfl

def s1 : System 2 := s0.translateCore core0 12 .read 123

theorem reach1 : Reachable 12 s1 :=
  Reachable.step s0 s1 reach0 (Step.translateStep core0 .read 123 s0)

example : s1.Agrees := (tlb_shootdown_consistency reach1).1

example : s1.tlbs core0 (0, 0) = some ⟨100, fun _ => true⟩ := rfl

example : (translate (s1.tables (s1.running core0)) (s1.slice core0) 12 .read 123).1 =
    .ok (100 * pageSize 12 + offset 12 123) := rfl

def s1b : System 2 := s1.translateCore core0 12 .read 4146

theorem reach1b : Reachable 12 s1b :=
  Reachable.step s1 s1b reach1 (Step.translateStep core0 .read 4146 s1)

example : s1b.Agrees := (tlb_shootdown_consistency reach1b).1

example : s1b.tlbs core0 (0, 0) = some ⟨100, fun _ => true⟩ := rfl

example : s1b.tlbs core0 (0, 1) = some ⟨200, fun | .read => true | _ => false⟩ := rfl

def s1c : System 2 := s1b.translateCore core1 12 .read 123

theorem reach1c : Reachable 12 s1c :=
  Reachable.step s1b s1c reach1b (Step.translateStep core1 .read 123 s1b)

example : s1c.Agrees := (tlb_shootdown_consistency reach1c).1

example : s1c.tlbs core1 (0, 0) = some ⟨100, fun _ => true⟩ := rfl

def testEntryAt' (addr : Nat) : PageTableEntry :=
  if addr = 0 then ⟨true, true, ⟨101, fun _ => true⟩⟩
  else if addr = 8 then ⟨true, true, ⟨200, fun | .read => true | _ => false⟩⟩
  else ⟨false, false, ⟨0, fun _ => false⟩⟩

def testTable' : PageTable := ⟨0, 8, by decide, testEntryAt'⟩

def s2 : System 2 :=
  ⟨Function.update testTables 0 testTable',
   fun c key => if key = (0, 0) then none else s1c.tlbs c key,
   s1c.running⟩

theorem shootdown12 : Shootdown s1c s2 0 0 := by
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · intro a ha
    simp only [s2, s1c, s1b, s1, s0, System.translateCore]
    rw [Function.update_of_ne ha]
  · intro addr hne
    simp only [s2, s1c, s1b, s1, s0, System.translateCore] at hne ⊢
    have haddr0 : (testTables 0).entryAddress 0 = 0 := rfl
    rw [haddr0] at hne
    have hT0 : testTables 0 = testTable := rfl
    simp only [Function.update_self, hT0, testTable, testTable', testEntryAt,
      testEntryAt'] at ⊢
    by_cases h8 : addr = 8
    · simp [h8]
    · simp [hne, h8]
  · intro c key hkey
    simp only [s2]
    simp [hkey]
  · intro c
    simp only [s2]
    simp

theorem reach2 : Reachable 12 s2 :=
  Reachable.step s1c s2 reach1c (Step.shootdownStep s1c s2 0 0 shootdown12)

example : s2.Agrees := (tlb_shootdown_consistency reach2).1

example : s2.tlbs core0 (0, 0) = none := rfl

example : s2.tlbs core0 (0, 1) = some ⟨200, fun | .read => true | _ => false⟩ := rfl

example : s2.tlbs core1 (0, 0) = none := rfl

def s2c : System 2 := s2.translateCore core1 12 .read 123

theorem reach2c : Reachable 12 s2c :=
  Reachable.step s2 s2c reach2 (Step.translateStep core1 .read 123 s2)

example : s2c.Agrees := (tlb_shootdown_consistency reach2c).1

example : s2c.tlbs core1 (0, 0) = some ⟨101, fun _ => true⟩ := rfl

example : s2c.tlbs core0 (0, 1) = some ⟨200, fun | .read => true | _ => false⟩ := rfl

def sFlush : System 2 :=
  ⟨s2c.tables, Function.update s2c.tlbs core0 (fun _ => none),
   Function.update s2c.running core0 1⟩

theorem switchFlush : ContextSwitch s2c sFlush core0 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro c' hc
    simp only [sFlush]
    rw [Function.update_of_ne hc]
  · left
    simp only [sFlush]
    rw [Function.update_self]

theorem reachFlush : Reachable 12 sFlush :=
  Reachable.step s2c sFlush reach2c (Step.switchStep s2c sFlush core0 1 switchFlush)

example : sFlush.Agrees := (tlb_shootdown_consistency reachFlush).1

example : sFlush.tlbs core0 (0, 1) = none := rfl

example : sFlush.tlbs core1 (0, 0) = some ⟨101, fun _ => true⟩ := rfl

def sKeep : System 2 := ⟨s2c.tables, s2c.tlbs, Function.update s2c.running core0 1⟩

theorem switchKeep : ContextSwitch s2c sKeep core0 1 := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro c' _
    rfl
  · right
    rfl

theorem reachKeep : Reachable 12 sKeep :=
  Reachable.step s2c sKeep reach2c (Step.switchStep s2c sKeep core0 1 switchKeep)

example : sKeep.Agrees := (tlb_shootdown_consistency reachKeep).1

example : sKeep.tlbs core0 (0, 1) = some ⟨200, fun | .read => true | _ => false⟩ := rfl

example : sKeep.tlbs core1 (0, 0) = some ⟨101, fun _ => true⟩ := rfl

example : (translate (s1b.tables (s1b.running core0)) (s1b.slice core0) 12 .read 123).1 =
    Except.map (fun m : Mapping => m.frame * pageSize 12 + offset 12 123)
      (walk (s1b.tables (s1b.running core0)) .read (vpn 12 123)) :=
  (tlb_shootdown_consistency reach1b).2 core0 .read 123

example : (translate (s2c.tables (s2c.running core1)) (s2c.slice core1) 12 .read 123).1 =
    Except.map (fun m : Mapping => m.frame * pageSize 12 + offset 12 123)
      (walk (s2c.tables (s2c.running core1)) .read (vpn 12 123)) :=
  (tlb_shootdown_consistency reach2c).2 core1 .read 123

example : (translate (sKeep.tables (sKeep.running core0)) (sKeep.slice core0) 12 .read 123).1 =
    .ok (100 * pageSize 12 + offset 12 123) := rfl

example : (translate (sKeep.tables (sKeep.running core0)) (sKeep.slice core0) 12 .read 4146).1 =
    .ok (300 * pageSize 12 + offset 12 4146) := rfl

example : (translate (sKeep.tables (sKeep.running core0)) (sKeep.slice core0) 12 .write 4146).1 =
    .ok (300 * pageSize 12 + offset 12 4146) := rfl

end CSLibExtTest.ComputerScience.TlbShootdownConsistency
