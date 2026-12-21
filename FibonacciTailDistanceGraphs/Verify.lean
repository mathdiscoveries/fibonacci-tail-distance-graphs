module

public import FibonacciTailDistanceGraphs

/-!
# Verification Harness (`FibonacciTailDistanceGraphs`)

Explicit `#check` and `#print axioms` audit covering all 9 compared theorems
(6 core + 3 auxiliary) plus 3 supporting library declarations.
-/

#check @FibonacciTailDistanceGraphs.four_coloring_period_two_fib
#print axioms FibonacciTailDistanceGraphs.four_coloring_period_two_fib

#check @FibonacciTailDistanceGraphs.not_four_colorable
#print axioms FibonacciTailDistanceGraphs.not_four_colorable

#check @FibonacciTailDistanceGraphs.fib_mul_phi_eq
#print axioms FibonacciTailDistanceGraphs.fib_mul_phi_eq

#check @FibonacciTailDistanceGraphs.fiveColoring_isProper
#print axioms FibonacciTailDistanceGraphs.fiveColoring_isProper

#check @FibonacciTailDistanceGraphs.exact_five_colors_of_ge_four
#print axioms FibonacciTailDistanceGraphs.exact_five_colors_of_ge_four

#check @FibonacciTailDistanceGraphs.not_five_colorable_two_on_thirteen
#print axioms FibonacciTailDistanceGraphs.not_five_colorable_two_on_thirteen

#check @FibonacciTailDistanceGraphs.witnessColoring36
#print axioms FibonacciTailDistanceGraphs.witnessColoring36

#check @FibonacciTailDistanceGraphs.witnessColoring36_isProper
#print axioms FibonacciTailDistanceGraphs.witnessColoring36_isProper

#check @FibonacciTailDistanceGraphs.five_colorable_three_on_thirty_six
#print axioms FibonacciTailDistanceGraphs.five_colorable_three_on_thirty_six

#check @FibonacciTailDistanceGraphs.not_five_colorable_three
#print axioms FibonacciTailDistanceGraphs.not_five_colorable_three

#check @FibonacciTailDistanceGraphs.sixColoring_isProper
#print axioms FibonacciTailDistanceGraphs.sixColoring_isProper

#check @FibonacciTailDistanceGraphs.exact_six_colors_two_and_three
#print axioms FibonacciTailDistanceGraphs.exact_six_colors_two_and_three
