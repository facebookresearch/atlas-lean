/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.SchurSiegelSmyth.OrloskiSardariSmith2025.Certificate

/-!
# Trace certificate panels 23

The intervals cover scaled abscissae from `39895` to `47298`.
-/

namespace MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025

-- Lake runs the shards in parallel; keep one reduction in memory per shard.
set_option Elab.async false
set_option maxRecDepth 100000

private def ends3008 : List ℕ :=
  [39907, 39919, 39931, 39943, 39955, 39967, 39979, 39991]

private def ends3016 : List ℕ :=
  [40003, 40015, 40027, 40039, 40051, 40064, 40077, 40090]

private def ends3024 : List ℕ :=
  [40103, 40116, 40129, 40142, 40155, 40168, 40180, 40192]

private def ends3032 : List ℕ :=
  [40204, 40216, 40228, 40241, 40254, 40268, 40283, 40299]

private def ends3040 : List ℕ :=
  [40318, 40340, 40367, 40400, 40443, 40501, 40580, 40688]

private def ends3048 : List ℕ :=
  [40834, 41024, 41273, 41596, 42019, 42576, 43333, 43862]

private def ends3056 : List ℕ :=
  [44281, 44612, 44871, 45075, 45229, 45344, 45433, 45504]

private def ends3064 : List ℕ :=
  [45562, 45609, 45648, 45679, 45705, 45727, 45746, 45763]

private def ends3072 : List ℕ :=
  [45778, 45793, 45808, 45824, 45840, 45858, 45878, 45900]

private def ends3080 : List ℕ :=
  [45924, 45951, 45980, 46009, 46037, 46063, 46086, 46107]

private def ends3088 : List ℕ :=
  [46126, 46142, 46157, 46172, 46187, 46203, 46222, 46245]

private def ends3096 : List ℕ :=
  [46276, 46319, 46379, 46435, 46480, 46514, 46541, 46563]

private def ends3104 : List ℕ :=
  [46582, 46599, 46614, 46629, 46644, 46659, 46675, 46692]

private def ends3112 : List ℕ :=
  [46710, 46729, 46749, 46769, 46790, 46811, 46832, 46853]

private def ends3120 : List ℕ :=
  [46874, 46894, 46913, 46932, 46950, 46968, 46985, 47001]

private def ends3128 : List ℕ :=
  [47017, 47032, 47047, 47062, 47077, 47093, 47109, 47126]

private def ends3136 : List ℕ :=
  [47144, 47163, 47183, 47204, 47226, 47249, 47273, 47298]

private theorem checked3008 :
    check logs polys 39895 (fourier 39895) ends3008 39991 = true := by
  decide +kernel

private theorem checked3016 :
    check logs polys 39991 (fourier 39991) ends3016 40090 = true := by
  decide +kernel

private theorem checked3024 :
    check logs polys 40090 (fourier 40090) ends3024 40192 = true := by
  decide +kernel

private theorem checked3032 :
    check logs polys 40192 (fourier 40192) ends3032 40299 = true := by
  decide +kernel

private theorem checked3040 :
    check logs polys 40299 (fourier 40299) ends3040 40688 = true := by
  decide +kernel

private theorem checked3048 :
    check logs polys 40688 (fourier 40688) ends3048 43862 = true := by
  decide +kernel

private theorem checked3056 :
    check logs polys 43862 (fourier 43862) ends3056 45504 = true := by
  decide +kernel

private theorem checked3064 :
    check logs polys 45504 (fourier 45504) ends3064 45763 = true := by
  decide +kernel

private theorem checked3072 :
    check logs polys 45763 (fourier 45763) ends3072 45900 = true := by
  decide +kernel

private theorem checked3080 :
    check logs polys 45900 (fourier 45900) ends3080 46107 = true := by
  decide +kernel

private theorem checked3088 :
    check logs polys 46107 (fourier 46107) ends3088 46245 = true := by
  decide +kernel

private theorem checked3096 :
    check logs polys 46245 (fourier 46245) ends3096 46563 = true := by
  decide +kernel

private theorem checked3104 :
    check logs polys 46563 (fourier 46563) ends3104 46692 = true := by
  decide +kernel

private theorem checked3112 :
    check logs polys 46692 (fourier 46692) ends3112 46853 = true := by
  decide +kernel

private theorem checked3120 :
    check logs polys 46853 (fourier 46853) ends3120 47001 = true := by
  decide +kernel

private theorem checked3128 :
    check logs polys 47001 (fourier 47001) ends3128 47126 = true := by
  decide +kernel

private theorem checked3136 :
    check logs polys 47126 (fourier 47126) ends3136 47298 = true := by
  decide +kernel

/-- Checked panels with scaled endpoints `39895` and `47298`. -/
public def panels23 : Panels 39895 47298 :=
  (Panels.join
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3008 checked3008)
            (Panels.block ends3016 checked3016))
          (Panels.join
            (Panels.block ends3024 checked3024)
            (Panels.block ends3032 checked3032)))
        (Panels.join
          (Panels.join
            (Panels.block ends3040 checked3040)
            (Panels.block ends3048 checked3048))
          (Panels.join
            (Panels.block ends3056 checked3056)
            (Panels.block ends3064 checked3064))))
      (Panels.join
        (Panels.join
          (Panels.join
            (Panels.block ends3072 checked3072)
            (Panels.block ends3080 checked3080))
          (Panels.join
            (Panels.block ends3088 checked3088)
            (Panels.block ends3096 checked3096)))
        (Panels.join
          (Panels.join
            (Panels.block ends3104 checked3104)
            (Panels.block ends3112 checked3112))
          (Panels.join
            (Panels.block ends3120 checked3120)
            (Panels.join
              (Panels.block ends3128 checked3128)
              (Panels.block ends3136 checked3136))))))

end MathlibExt.NumberTheory.SchurSiegelSmyth.TraceCertificate2025
