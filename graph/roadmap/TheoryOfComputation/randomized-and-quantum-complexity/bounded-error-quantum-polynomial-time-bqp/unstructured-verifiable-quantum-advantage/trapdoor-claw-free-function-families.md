# Trapdoor claw-free function families

The trapdoor claw-free function family conditions on the data of a [family](trapdoor-claw-free-function-family-specifications/family.md) come in three variants: the ideal variant is [Exact](trapdoor-claw-free-function-family-specifications/exact.md), the ideal adaptive-hardcore-bit variant is [Adaptive Exact](trapdoor-claw-free-function-family-specifications/adaptive-exact.md), and the noisy (NTCF) variant is [Noisy](trapdoor-claw-free-function-family-specifications/noisy.md). The definition does not assert that any such family exists. Efficiency means exact fair-bit sampling with negligible time overrun, deterministic polynomial time, and the uniform circuit convention of [Is QPT](trapdoor-claw-free-function-family-specifications/is-qpt.md); in the noisy variant the superposition over the range of the approximating densities is required only up to a uniform negligible squared Euclidean error, up to a global phase and with a normalized ancillary state.

## Remarks

The source's claims beyond the statement above.

"Unfortunately, we do not know how to construct a function family that exactly satisfies all these requirements under standard cryptographic assumptions." (Brakerski, Christiano, Mahadev, Vazirani and Vidick, arXiv:1804.00640v4, §3, second paragraph.)

"In this section we present our LWE-based construction of an NTCF." (Brakerski, Christiano, Mahadev, Vazirani and Vidick, arXiv:1804.00640v4, §4, first paragraph.)

## Sources

- Zvika Brakerski, Paul Christiano, Urmila Mahadev, Umesh Vazirani, Thomas Vidick, "A cryptographic test of quantumness and certifiable randomness from a single quantum device", FOCS (2018), Journal of the ACM 68(5) (2021); arXiv:1804.00640.
