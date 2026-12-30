# Decode fir eq output Perturbed of no overflow

Refinement: with no overflow, the decoded output is exactly the
perturbed fold whose coefficient, input and product perturbations are
the actual decoding and rounding errors of the integer computation and
whose accumulation errors are zero. Overflow only removes this
guarantee: the equation fails on a trace whose running sum saturates at
exactly one step, and still holds on a trace where only a rounded
product leaves the code range. Any natural width `w` is allowed (at `w = 0`, `signedMinCode 0 = -1` and `signedMaxCode 0 = 0`).
