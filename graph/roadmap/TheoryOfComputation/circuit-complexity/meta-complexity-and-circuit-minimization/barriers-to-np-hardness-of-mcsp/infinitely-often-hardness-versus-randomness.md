# Infinitely-often hardness versus randomness

Two forms of the hardness-versus-randomness trade-off, as stated by Kabanets and Cai: if $\mathrm{E}$ contains a family of Boolean functions $f_n:\{0,1\}^n\to\{0,1\}$ of circuit complexity at least $2^{\epsilon n}$ for some $\epsilon>0$ infinitely often (i.o.), then $\mathrm{BPP}=\mathrm{P}$ i.o. (Impagliazzo–Wigderson); and if $\mathrm{EXP}$ contains a family of Boolean functions of superpolynomial circuit complexity i.o., then $\mathrm{BPP}\subseteq\mathrm{SUBEXP}$ i.o. (Babai–Fortnow–Nisan–Wigderson). "i.o." means for infinitely many input lengths.

## Expansion

Kabanets and Cai state both as theorems with the i.o. qualification and cite the original papers. A good expansion gives each statement, with the meaning of "i.o." for $\mathrm{BPP}=\mathrm{P}$ and $\mathrm{BPP}\subseteq\mathrm{SUBEXP}$ (the simulation of every language of the class at infinitely many input lengths), from a source that proves or states the infinitely-often form: Impagliazzo and Wigderson (STOC 1997) and Babai, Fortnow, Nisan and Wigderson (*Computational Complexity* 3, 1993).

## Depends on

- [BPP](../../../complexity-classes/time-and-space-complexity-classes/bpp.md)
- [The class E](../../../complexity-classes/time-and-space-complexity-classes/e.md)
- [The complexity class P](../../../complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

- [Impagliazzo-Wigderson: exponential circuit hardness in E derandomizes BPP](../../../pseudorandomness-and-one-way-functions/nisan-wigderson.md)

## Sources

- Valentine Kabanets, Jin-Yi Cai, "Circuit Minimization Problem", *Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (STOC)*, 2000, https://doi.org/10.1145/335305.335314; read in the full version dated 15 November 1999 (ECCC TR99-045), whose numbering is used here: Theorems 16 (Impagliazzo–Wigderson) and 17 (Babai–Fortnow–Nisan–Wigderson).
