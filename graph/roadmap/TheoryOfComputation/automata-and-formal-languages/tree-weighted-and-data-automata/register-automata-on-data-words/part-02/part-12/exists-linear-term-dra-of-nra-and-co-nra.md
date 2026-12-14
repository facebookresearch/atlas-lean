# $\mathrm{NRA} \cap \mathrm{coNRA} \subseteq \mathrm{LinearTermDRA}$ over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$

**$\mathrm{NRA} \cap \mathrm{coNRA} \subseteq \mathrm{LinearTermDRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** For a finite label set $S$, if a data language $L$ over
`vecF2Structure` and its complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ and
its complement are both recognized by deterministic `LinearTermRA`s. The deterministic automaton may
store $r_j + x$ in a register, whereas a `RegisterAutomaton` stores only input letters.
