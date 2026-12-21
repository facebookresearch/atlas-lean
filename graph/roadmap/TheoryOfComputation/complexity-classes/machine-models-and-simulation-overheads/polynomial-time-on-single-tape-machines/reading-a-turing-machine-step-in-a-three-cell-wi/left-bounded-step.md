# Step with a left endpoint

Write and update the state as for `step`, but clamp the new
head position to $\max(0,h')$. On nonnegative head positions this makes a left move from zero
stay at zero, without undoing the write. Accept and reject remain absorbing.

## Sources

- Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. The left-end step preserving the write on a blocked move is defined here.
