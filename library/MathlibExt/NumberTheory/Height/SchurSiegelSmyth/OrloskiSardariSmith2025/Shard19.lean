/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 19

The intervals cover scaled abscissae from `34103` to `35079`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2456 : List ℕ :=
  [34109, 34115, 34121, 34127, 34133, 34139, 34145, 34151]

private def ends2464 : List ℕ :=
  [34157, 34163, 34169, 34175, 34181, 34187, 34193, 34199]

private def ends2472 : List ℕ :=
  [34205, 34211, 34217, 34223, 34229, 34235, 34241, 34248]

private def ends2480 : List ℕ :=
  [34255, 34262, 34269, 34276, 34283, 34290, 34297, 34304]

private def ends2488 : List ℕ :=
  [34311, 34318, 34325, 34332, 34339, 34346, 34353, 34360]

private def ends2496 : List ℕ :=
  [34367, 34374, 34381, 34388, 34395, 34402, 34409, 34416]

private def ends2504 : List ℕ :=
  [34423, 34430, 34437, 34444, 34451, 34458, 34465, 34472]

private def ends2512 : List ℕ :=
  [34479, 34486, 34493, 34500, 34507, 34514, 34521, 34528]

private def ends2520 : List ℕ :=
  [34535, 34542, 34550, 34558, 34566, 34574, 34582, 34590]

private def ends2528 : List ℕ :=
  [34598, 34606, 34614, 34622, 34629, 34636, 34643, 34650]

private def ends2536 : List ℕ :=
  [34657, 34664, 34671, 34678, 34685, 34692, 34699, 34706]

private def ends2544 : List ℕ :=
  [34713, 34720, 34727, 34734, 34741, 34748, 34755, 34762]

private def ends2552 : List ℕ :=
  [34769, 34776, 34783, 34791, 34799, 34807, 34815, 34823]

private def ends2560 : List ℕ :=
  [34831, 34839, 34847, 34855, 34863, 34871, 34879, 34887]

private def ends2568 : List ℕ :=
  [34895, 34903, 34911, 34919, 34927, 34935, 34943, 34951]

private def ends2576 : List ℕ :=
  [34959, 34967, 34975, 34983, 34991, 34999, 35007, 35015]

private def ends2584 : List ℕ :=
  [35023, 35031, 35039, 35047, 35055, 35063, 35071, 35079]

private theorem checked2456 :
    check logs polys 34103 (fourier 34103) ends2456 34151 = true := by
  decide +kernel

private theorem checked2464 :
    check logs polys 34151 (fourier 34151) ends2464 34199 = true := by
  decide +kernel

private theorem checked2472 :
    check logs polys 34199 (fourier 34199) ends2472 34248 = true := by
  decide +kernel

private theorem checked2480 :
    check logs polys 34248 (fourier 34248) ends2480 34304 = true := by
  decide +kernel

private theorem checked2488 :
    check logs polys 34304 (fourier 34304) ends2488 34360 = true := by
  decide +kernel

private theorem checked2496 :
    check logs polys 34360 (fourier 34360) ends2496 34416 = true := by
  decide +kernel

private theorem checked2504 :
    check logs polys 34416 (fourier 34416) ends2504 34472 = true := by
  decide +kernel

private theorem checked2512 :
    check logs polys 34472 (fourier 34472) ends2512 34528 = true := by
  decide +kernel

private theorem checked2520 :
    check logs polys 34528 (fourier 34528) ends2520 34590 = true := by
  decide +kernel

private theorem checked2528 :
    check logs polys 34590 (fourier 34590) ends2528 34650 = true := by
  decide +kernel

private theorem checked2536 :
    check logs polys 34650 (fourier 34650) ends2536 34706 = true := by
  decide +kernel

private theorem checked2544 :
    check logs polys 34706 (fourier 34706) ends2544 34762 = true := by
  decide +kernel

private theorem checked2552 :
    check logs polys 34762 (fourier 34762) ends2552 34823 = true := by
  decide +kernel

private theorem checked2560 :
    check logs polys 34823 (fourier 34823) ends2560 34887 = true := by
  decide +kernel

private theorem checked2568 :
    check logs polys 34887 (fourier 34887) ends2568 34951 = true := by
  decide +kernel

private theorem checked2576 :
    check logs polys 34951 (fourier 34951) ends2576 35015 = true := by
  decide +kernel

private theorem checked2584 :
    check logs polys 35015 (fourier 35015) ends2584 35079 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `34103` and `35079`. -/
public def panels19 : Panels 34103 35079 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2456 checked2456)
            (Panels.block ends2464 checked2464))
          (Panels.join
            (Panels.block ends2472 checked2472)
            (Panels.block ends2480 checked2480)))
        (Panels.join
          (Panels.join
            (Panels.block ends2488 checked2488)
            (Panels.block ends2496 checked2496))
          (Panels.join
            (Panels.block ends2504 checked2504)
            (Panels.block ends2512 checked2512))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2520 checked2520)
            (Panels.block ends2528 checked2528))
          (Panels.join
            (Panels.block ends2536 checked2536)
            (Panels.block ends2544 checked2544)))
        (Panels.join
          (Panels.join
            (Panels.block ends2552 checked2552)
            (Panels.block ends2560 checked2560))
          (Panels.join
            (Panels.block ends2568 checked2568)
            (Panels.join
              (Panels.block ends2576 checked2576)
              (Panels.block ends2584 checked2584))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
