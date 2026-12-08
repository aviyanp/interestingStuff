-- Discovered by Antares GPU Bilinear Tensor Decomposition Engine (3x3 Sym Jordan)
-- Exact 10-multiplication symmetric bilinear algorithm for 3x3 symmetric Jordan product C = AB + BA (63.0% / 2.70x fewer muls than naive 27).
set_option linter.unusedVariables false

section AntaresJordan3x3Rank10

def M1 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a00) + (2 * a01) + a02) * ((2 * b00) + (2 * b01) + b02)
def M2 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((-a01) + a02 + a12) * ((-b01) + b02 + b12)
def M3 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  (a02 + (-2 * a12) + (2 * a22)) * (b02 + (-2 * b12) + (2 * b22))
def M4 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  (a01 + (-2 * a11) + (2 * a12)) * (b01 + (-2 * b11) + (2 * b12))
def M5 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a02) + (-a12) + (-2 * a22)) * ((2 * b02) + (-b12) + (-2 * b22))
def M6 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a01) + (-a11) + (-2 * a12)) * ((2 * b01) + (-b11) + (-2 * b12))
def M7 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a02) + (2 * a12) + a22) * ((2 * b02) + (2 * b12) + b22)
def M8 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a01) + (2 * a11) + a12) * ((2 * b01) + (2 * b11) + b12)
def M9 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  (a00 + (-2 * a01) + (2 * a02)) * (b00 + (-2 * b01) + (2 * b02))
def M10 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) : Int :=
  ((2 * a00) + (-a01) + (-2 * a02)) * ((2 * b00) + (-b01) + (-2 * b02))

theorem jordan3x3_rank10_c00 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (4 * M1 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M9 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M10 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (2 * (a00 * b00 + a01 * b01 + a02 * b02)) := by
  unfold M1 M9 M10
  grind

theorem jordan3x3_rank10_c01 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (2 * M1 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (18 * M2 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-1 * M4 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-4 * M6 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (2 * M8 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-4 * M9 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-1 * M10 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (a00 * b01 + a01 * b11 + a02 * b12 + b00 * a01 + b01 * a11 + b02 * a12) := by
  unfold M1 M2 M4 M6 M8 M9 M10
  grind

theorem jordan3x3_rank10_c02 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (1 * M1 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-18 * M2 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (1 * M3 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-2 * M5 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M7 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M9 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-2 * M10 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (a00 * b02 + a01 * b12 + a02 * b22 + b00 * a02 + b01 * a12 + b02 * a22) := by
  unfold M1 M2 M3 M5 M7 M9 M10
  grind

theorem jordan3x3_rank10_c11 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (4 * M4 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M6 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M8 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (2 * (a01 * b01 + a11 * b11 + a12 * b12)) := by
  unfold M4 M6 M8
  grind

theorem jordan3x3_rank10_c12 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (-18 * M2 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-2 * M3 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (-2 * M4 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (1 * M5 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M6 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M7 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (1 * M8 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (a01 * b02 + a11 * b12 + a12 * b22 + b01 * a02 + b11 * a12 + b12 * a22) := by
  unfold M2 M3 M4 M5 M6 M7 M8
  grind

theorem jordan3x3_rank10_c22 (a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22 : Int) :
    (4 * M3 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M5 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) + (4 * M7 a00 a01 a02 a11 a12 a22 b00 b01 b02 b11 b12 b22) = 18 * (2 * (a02 * b02 + a12 * b12 + a22 * b22)) := by
  unfold M3 M5 M7
  grind

end AntaresJordan3x3Rank10
