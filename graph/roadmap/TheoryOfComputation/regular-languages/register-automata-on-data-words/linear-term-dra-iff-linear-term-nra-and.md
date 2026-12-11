# $\mathrm{LinearTermDRA} = \mathrm{LinearTermNRA} \cap \mathrm{coLinearTermNRA}$ over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$

**$\mathrm{LinearTermDRA} = \mathrm{LinearTermNRA} \cap \mathrm{coLinearTermNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** For a finite label set $S$, a data language $L$ over
`vecF2Structure` is recognized by a deterministic `LinearTermRA` if and only if $L$ and its
complement are both recognized by `LinearTermRA`s with a positive number of registers and finitely
many control states. Klin, Lasota and Toruńczyk (FoSSaCS 2021, §9) conjecture
$\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for all oligomorphic $\omega$-stable atoms; a
`LinearTermRA` may store $r_j + x$ in a register, whereas a `RegisterAutomaton` stores only input
letters.
