# Running one Busy Beaver machine after another

For Busy Beaver machines $M$ with $a$ working states and $M'$ with $b$ working states there is a machine $M ; M'$ with $a + b$ working
states that runs $M$ and then $M'$: the working states of $M'$ are renumbered $a, \dots, a + b - 1$, and every transition of $M$ into the
halt state is redirected, with the same symbol written and the same head movement, into the initial state of $M'$.

**Theorem.** Suppose that $M$, started on the blank tape, halts in a configuration with head position $h$ and tape $\tau$. Then $M ; M'$,
started on the blank tape, passes through the same configurations as $M$ up to that point, and from then on through the configurations of
$M'$ started in its initial state with head position $h$ and tape $\tau$, with the states of $M'$ renumbered. In particular $M ; M'$ halts on
the blank tape if and only if that run of $M'$ halts, and it then halts with the same head position and tape as that run.

## Expansion

Statement prerequisites:

- [Busy Beaver machine](machine.md)
- [Busy Beaver machine configuration](config.md)
- [One step of a Busy Beaver machine](step.md)
- [Halting on the blank tape](halts.md)

## Sources

- T. Radó, "On non-computable functions", *Bell System Technical Journal* 41(3):877–884, 1962: Section V, the symbolic diagram
  $M_x^0 \to M_F \to M_F$ in the proof of the Theorem (p. 881), whose cards are "written out with consecutive indices".
- Pascal Michel, *The Busy Beaver Competition: a historical survey*, v7 (30 November 2022),
  §2, <https://arxiv.org/pdf/0906.3749v7>. Michel counts working states and requires a halting
  instruction to write one and move right. Here halting allows either bit and either movement.
  The $a+b$ construction, including an empty phase, preserves the head and tape at handover;
  this is proved here.
