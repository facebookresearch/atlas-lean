# To NFA

Configuration graph of a register automaton with simultaneous writes. Start at an initial
location with every register undefined. From the source of a rule with the current letter and a
true guard, move to its destination, putting the current atom in just the selected registers.
A finite sequence of letter–atom pairs is accepted if a path reading it ends at a final location;
the empty word requires a location that is both initial and final.
