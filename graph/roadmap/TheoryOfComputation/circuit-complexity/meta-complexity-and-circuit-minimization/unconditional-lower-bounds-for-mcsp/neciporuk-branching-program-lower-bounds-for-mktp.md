# Nečiporuk branching program lower bounds for MKTP

**Theorem (Cheraghchi–Hirahara–Myrisiotis–Yoshida).** There are constants $\kappa>0$ and $C>0$ with the following property. Let $m\ge3$ and $v$ be positive integers with $v\ge4\kappa\log N+4$, where $N=mv$, and let $\theta=N-v+\kappa\log N$. Then every deterministic [branching program](deterministic-nondeterministic-and-parity-branching-programs.md) that computes $\mathrm{MKTP}[\theta]$ on $N$-bit strings has size at least $CN^2/(v\log N)$, and every nondeterministic or parity branching program that computes it has size at least $CN^{1.5}/v$. Here $\mathrm{MKTP}[\theta]$ is the set of strings $x$ with $\mathrm{KT}(x)\le\theta$, and logarithms are to base $2$. For $v$ at most a constant times $\log N$ these bounds are $\Omega(N^2/\log^2 N)$ and $\Omega(N^{1.5}/\log N)$.

Size counts the labeled edges of a program, and KT and MKTP are as on [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md): symbol-output convention, and the efficient universal machine whose simulation guarantee includes linear time overhead for two-tape machines. The source states the theorem for MKTP, whose instances are pairs $(x,\theta)$, with the bounds $\Omega(N^2/\log^2 N)$ and $\Omega(N^{1.5}/\log N)$, and its proof takes $v=4\kappa\log N+4$.

## Remarks

The source's claims beyond the statement above. Cheraghchi, Hirahara, Myrisiotis and Yoshida (Section 1.1.2 and its footnote 2) note that these are the first nontrivial size lower bounds for nondeterministic and for parity branching programs computing MKTP and the best bounds Nečiporuk's method can give, and that the deterministic bound improves the earlier lower bound $N^{2-o(1)}$ for MKTP, obtained from a pseudorandom generator, and equals, up to a constant factor, the best lower bound then known for an explicit function. They also note that the proof uses neither a pseudorandom generator nor a hitting set generator.

## Depends on

- [Deterministic, nondeterministic and parity branching programs](deterministic-nondeterministic-and-parity-branching-programs.md)
- [KT complexity and the minimum KT problem MKTP](../reductions-to-mcsp-and-mktp/kt-complexity-and-mktp.md)

## Proof depends on

- [Nečiporuk's lower bounds for branching programs](neciporuk-lower-bounds-for-branching-programs.md)
- [MKTP has exponentially many subfunctions on logarithmic blocks](mktp-has-many-subfunctions-on-logarithmic-blocks.md)

## Sources

- Mahdi Cheraghchi, Shuichi Hirahara, Dimitrios Myrisiotis, Yuichi Yoshida, "One-Tape Turing Machine and Branching Program Lower Bounds for MCSP", *38th International Symposium on Theoretical Aspects of Computer Science (STACS 2021)*, LIPIcs 187, paper 23, https://doi.org/10.4230/LIPIcs.STACS.2021.23 (Theorem 4 and Section 1.1.2 with footnote 2; Section 2.4 for the models; Section 4, where Theorem 4 follows from Theorems 25 and 26).
