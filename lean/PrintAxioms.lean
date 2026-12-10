/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-/
module

public import RegistrySolution

/-! # Kernel dependency report for all 8 compared Palomar declarations -/

#check @Schmidt.sparse_elimination
#print axioms Schmidt.sparse_elimination

#check @Schmidt.finite_bounded_hyperplanes
#print axioms Schmidt.finite_bounded_hyperplanes

#check @Schmidt.nochka_greedy_bound
#print axioms Schmidt.nochka_greedy_bound

#check @Schmidt.endpoint_minor_sum
#print axioms Schmidt.endpoint_minor_sum

#check @Schmidt.levin_terminal_dimension
#print axioms Schmidt.levin_terminal_dimension

#check @Schmidt.real_proportional_dimension
#print axioms Schmidt.real_proportional_dimension

#check @Schmidt.quadratic_exception
#print axioms Schmidt.quadratic_exception

#check @Schmidt.polynomial_root_transfer
#print axioms Schmidt.polynomial_root_transfer
