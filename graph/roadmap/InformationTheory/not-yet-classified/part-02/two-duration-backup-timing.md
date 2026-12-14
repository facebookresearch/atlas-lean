# The exact price interval for delaying a backup until the short job would finish

A primary request lasts $a$ or $b$, where $0\lt a\lt b$, and is short (lasts $a$) with probability $p$,
where $0\lt p<1$. A single independent
backup lasts a uniform time on $[0,B]$, $B\ge b$, and incurs fee $h$ only if launched while
the primary is outstanding. Minimize expected completion time plus fees. It suffices to
compare launching immediately, launching at $a$ if still needed, and never launching.
The delayed launch is uniquely best among all nonnegative launch times exactly when $h$
is strictly between $[pa^2+(1-p)(2ab-a^2)]/(2Bp)$ and $(b-a)^2/(2B)$. The interval may
be empty, in which case no price makes this delay strictly best.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Exercise III.20, p. 334 (unit-uniform draws; scale here is $B$). Proved here: the three timing candidates and the sharp delayed-launch fee interval. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
