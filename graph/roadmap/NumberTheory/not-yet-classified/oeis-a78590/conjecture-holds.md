# Exact divisibility fails in OEIS A078590

Let $a(0)=0$, $a(1)=a(2)=1$, and, for $n\ge 3$, let $a(n)$ be the natural-number quotient of
$2^{a(n-1)}+1$ by $a(n-2)$. It is not the case that $a(n-2)$ divides $2^{a(n-1)}+1$ for every
$n\ge 3$.

## Sources

- Benoit Cloitre, OEIS A078590 (2002), Comments ("Are all terms integers?"): https://oeis.org/A078590.
- KitaKen1, `seventh_step_fails` (divisibility fails at $n = 7$) and `current_formal_conjectures_target_false`: https://github.com/KitaKen1/oeis-a078590-counterexample/blob/3bdf1cee8e7e4cbc4fe83354e4be8ca1eee46de3/lean/OeisA78590CounterexampleFC.lean#L40-L53.
- Formal Conjectures (1bb238f2), `OeisA78590.a` (the recurrence) and the statement, listed as open there: https://github.com/google-deepmind/formal-conjectures/blob/1bb238f2be65a7d796fb29a15f1c89f764062515/FormalConjectures/OEIS/78590.lean.
