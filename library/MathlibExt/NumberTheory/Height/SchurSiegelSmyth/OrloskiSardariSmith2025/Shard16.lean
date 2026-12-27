/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 16

The intervals cover scaled abscissae from `30750` to `31692`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends2048 : List ℕ :=
  [30758, 30766, 30774, 30782, 30790, 30798, 30806, 30814]

private def ends2056 : List ℕ :=
  [30822, 30830, 30838, 30846, 30854, 30862, 30870, 30878]

private def ends2064 : List ℕ :=
  [30886, 30894, 30902, 30910, 30918, 30926, 30934, 30942]

private def ends2072 : List ℕ :=
  [30949, 30956, 30964, 30972, 30980, 30988, 30996, 31004]

private def ends2080 : List ℕ :=
  [31011, 31018, 31025, 31032, 31039, 31046, 31053, 31060]

private def ends2088 : List ℕ :=
  [31067, 31074, 31081, 31088, 31095, 31102, 31109, 31116]

private def ends2096 : List ℕ :=
  [31123, 31130, 31137, 31144, 31151, 31158, 31165, 31172]

private def ends2104 : List ℕ :=
  [31179, 31186, 31193, 31200, 31207, 31214, 31221, 31228]

private def ends2112 : List ℕ :=
  [31235, 31242, 31249, 31256, 31263, 31270, 31277, 31284]

private def ends2120 : List ℕ :=
  [31291, 31298, 31305, 31312, 31319, 31326, 31333, 31340]

private def ends2128 : List ℕ :=
  [31347, 31354, 31361, 31368, 31375, 31382, 31389, 31396]

private def ends2136 : List ℕ :=
  [31403, 31410, 31417, 31424, 31431, 31438, 31445, 31452]

private def ends2144 : List ℕ :=
  [31458, 31464, 31470, 31476, 31482, 31488, 31494, 31500]

private def ends2152 : List ℕ :=
  [31506, 31512, 31518, 31524, 31530, 31536, 31542, 31548]

private def ends2160 : List ℕ :=
  [31554, 31560, 31566, 31572, 31578, 31584, 31590, 31596]

private def ends2168 : List ℕ :=
  [31602, 31608, 31614, 31620, 31626, 31632, 31638, 31644]

private def ends2176 : List ℕ :=
  [31650, 31656, 31662, 31668, 31674, 31680, 31686, 31692]

private theorem checked2048 :
    check logs polys 30750 (fourier 30750) ends2048 30814 = true := by
  decide +kernel

private theorem checked2056 :
    check logs polys 30814 (fourier 30814) ends2056 30878 = true := by
  decide +kernel

private theorem checked2064 :
    check logs polys 30878 (fourier 30878) ends2064 30942 = true := by
  decide +kernel

private theorem checked2072 :
    check logs polys 30942 (fourier 30942) ends2072 31004 = true := by
  decide +kernel

private theorem checked2080 :
    check logs polys 31004 (fourier 31004) ends2080 31060 = true := by
  decide +kernel

private theorem checked2088 :
    check logs polys 31060 (fourier 31060) ends2088 31116 = true := by
  decide +kernel

private theorem checked2096 :
    check logs polys 31116 (fourier 31116) ends2096 31172 = true := by
  decide +kernel

private theorem checked2104 :
    check logs polys 31172 (fourier 31172) ends2104 31228 = true := by
  decide +kernel

private theorem checked2112 :
    check logs polys 31228 (fourier 31228) ends2112 31284 = true := by
  decide +kernel

private theorem checked2120 :
    check logs polys 31284 (fourier 31284) ends2120 31340 = true := by
  decide +kernel

private theorem checked2128 :
    check logs polys 31340 (fourier 31340) ends2128 31396 = true := by
  decide +kernel

private theorem checked2136 :
    check logs polys 31396 (fourier 31396) ends2136 31452 = true := by
  decide +kernel

private theorem checked2144 :
    check logs polys 31452 (fourier 31452) ends2144 31500 = true := by
  decide +kernel

private theorem checked2152 :
    check logs polys 31500 (fourier 31500) ends2152 31548 = true := by
  decide +kernel

private theorem checked2160 :
    check logs polys 31548 (fourier 31548) ends2160 31596 = true := by
  decide +kernel

private theorem checked2168 :
    check logs polys 31596 (fourier 31596) ends2168 31644 = true := by
  decide +kernel

private theorem checked2176 :
    check logs polys 31644 (fourier 31644) ends2176 31692 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `30750` and `31692`. -/
public def panels16 : Panels 30750 31692 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2048 checked2048)
            (Panels.block ends2056 checked2056))
          (Panels.join
            (Panels.block ends2064 checked2064)
            (Panels.block ends2072 checked2072)))
        (Panels.join
          (Panels.join
            (Panels.block ends2080 checked2080)
            (Panels.block ends2088 checked2088))
          (Panels.join
            (Panels.block ends2096 checked2096)
            (Panels.block ends2104 checked2104))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends2112 checked2112)
            (Panels.block ends2120 checked2120))
          (Panels.join
            (Panels.block ends2128 checked2128)
            (Panels.block ends2136 checked2136)))
        (Panels.join
          (Panels.join
            (Panels.block ends2144 checked2144)
            (Panels.block ends2152 checked2152))
          (Panels.join
            (Panels.block ends2160 checked2160)
            (Panels.join
              (Panels.block ends2168 checked2168)
              (Panels.block ends2176 checked2176))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
