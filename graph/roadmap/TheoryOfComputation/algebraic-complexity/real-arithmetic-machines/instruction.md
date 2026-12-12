# Instruction

Instructions of a unit-cost arithmetic RAM. Operand fields are register addresses;
indirect reads and writes copy one word or reject a nonintegral or negative address. There
is no floor instruction returning a rounded real. Branch destinations are absolute
instruction indices: `branchLE a b yes no` continues at `yes` if word `a` is at most word `b`,
else at `no`. `literal` loads a natural number, never a real oracle or function.
