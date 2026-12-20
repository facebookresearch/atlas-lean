# Shaltiel–Viola: distinguishers for the coin problem compute majority in AC0

**Theorem (Shaltiel–Viola).** Let $A$ be an algorithm that distinguishes, with constant distinguishing probability, between $n$-bit uniformly random strings and $n$-bit strings sampled so that each bit is independently set to $1$ with probability $1/2 - \varepsilon$ (and to $0$ otherwise). Then there is a non-uniform [$\mathrm{AC}^0$](../../../complexity-classes/time-and-space-complexity-classes/ac0.md) circuit of size $\mathrm{poly}(n/\varepsilon)$ that computes the [majority function](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md) on binary inputs of length $1/\varepsilon$, using $A$-oracle gates.

## Expansion

A good expansion fixes the quantifiers the source leaves implicit (for each constant distinguishing advantage, the polynomial in $\mathrm{poly}(n/\varepsilon)$ and the depth of the circuit), defines $\mathrm{AC}^0$ circuits with oracle gates, and proves the reduction as Shaltiel and Viola do.

## Depends on

- [AC0](../../../complexity-classes/time-and-space-complexity-classes/ac0.md)
- [Majority](../../../complexity-classes/time-and-space-complexity-classes/majority-dec.md)

## Sources

- Alexander Golovnev, Rahul Ilango, Russell Impagliazzo, Valentine Kabanets, Antonina Kolokolova, Avishay Tal, "AC^0[p] Lower Bounds Against MCSP via the Coin Problem", *46th International Colloquium on Automata, Languages, and Programming (ICALP 2019)*, LIPIcs 132, 66:1–66:15, https://doi.org/10.4230/LIPIcs.ICALP.2019.66: Theorem 2.5, p. 66:6, credited to [29].
- R. Shaltiel and E. Viola, "Hardness amplification proofs require majority", *SIAM Journal on Computing* 39(7) (2010), 3122–3154, https://doi.org/10.1137/080735096; cited by Golovnev et al. as [29]; not read.
