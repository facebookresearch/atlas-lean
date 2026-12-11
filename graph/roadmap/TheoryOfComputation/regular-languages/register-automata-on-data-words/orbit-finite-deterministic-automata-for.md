# Orbit-finite deterministic automata for $\mathrm{NRA} \cap \mathrm{coNRA}$ over $(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$

**Orbit-finite deterministic automata for $\mathrm{NRA} \cap \mathrm{coNRA}$ over
$(\mathbb{F}_2^{(\mathbb{N})}, +, 0)$.** If a data language $L$ over `vecF2Structure` and its
complement are both NRA-recognizable (`IsNRARecognizable`), then $L$ is accepted by an orbit-finite
deterministic nominal automaton (`OrbitFiniteDA VecF2Aut VecF2 S Q`). Klin, Lasota and Toruńczyk
(FoSSaCS 2021, §9) conjecture $\mathrm{NRA} \cap \mathrm{coNRA} = \mathrm{DRA}$ for all oligomorphic
$\omega$-stable atoms; this theorem concerns orbit-finite deterministic automata, not deterministic
register automata.
