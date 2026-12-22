# Doob's upcrossing bound

For a real discrete-time submartingale $X$ under a finite measure and real levels $a,b$, the nonnegative part of $b-a$ times the extended nonnegative integral of the upcrossing quantity for these levels is at most the extended nonnegative supremum over $N$ of the integrals of $(X_N-a)^+$, where $z^+=\max(z,0)$. This quantity is the extended nonnegative supremum over all finite horizons $N$ of the finite-horizon values and may be infinite. When $a<b$, it counts successive passages, looking first for a value at most $a$, then one at least $b$. At horizon $N$, only completions strictly before $N$ count. For $b≤a$ the prefactor is zero, so the inequality is automatic. Even if every finite-horizon integral on the right is finite, their supremum can be infinite.

## Idea

Each completed crossing from below $a$ to above $b$ yields at least the gap between the levels. Terminal gains control how often such crossings can occur.

## Statements

- [A uniform bound on expected crossings](a-uniform-bound-on-expected-crossings.md) (`MeasureTheory.Submartingale.mul_lintegral_upcrossings_le_lintegral_pos_part`)
