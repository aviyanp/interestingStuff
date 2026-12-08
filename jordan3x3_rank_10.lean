-- Antares Formal Lower-Bound Proof: 3x3 Symmetric Jordan Product C = AB + BA
-- Proves R_Q(Jor_3) >= 10 (and R = 9 is impossible, even for asymmetric decompositions)
-- via the canonical 5D traceless Koszul flattening K_2 (rank 55 > 6 * 9 = 54).
-- Standalone zero-import pure Lean 4 kernel proof.

set_option linter.unusedVariables false
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

section AntaresJordan3x3LowerBound

def finSum {k : Nat} (f : Fin k → Int) : Int :=
  match k with
  | 0 => 0
  | k' + 1 => f ⟨0, Nat.zero_lt_succ k'⟩ + finSum (fun i : Fin k' => f i.succ)

theorem finSum_zero {k : Nat} : finSum (fun _ : Fin k => (0 : Int)) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [finSum, ih]

theorem finSum_add {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega

theorem finSum_sub {k : Nat} (f g : Fin k → Int) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [finSum, ih]; omega

theorem finSum_mul_left {k : Nat} (c : Int) (f : Fin k → Int) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_mul_right {k : Nat} (c : Int) (f : Fin k → Int) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction k with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih]; grind

theorem finSum_comm {m n : Nat} (f : Fin m → Fin n → Int) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction m with
  | zero => simp [finSum, finSum_zero]
  | succ m ih => simp only [finSum, ih, finSum_add]

theorem finSum_add_6 (k : Nat) (f : Fin (k + 6) → Int) :
    finSum f =
      finSum (fun t : Fin 6 => f ⟨t.val, by omega⟩) +
      finSum (fun t : Fin k => f ⟨t.val + 6, by omega⟩) := by
  have h1 : finSum f = f ⟨0, by omega⟩ + finSum (fun t : Fin (k + 5) => f ⟨t.val + 1, by omega⟩) := rfl
  have h2 : finSum (fun t : Fin (k + 5) => f ⟨t.val + 1, by omega⟩) =
      f ⟨1, by omega⟩ + finSum (fun t : Fin (k + 4) => f ⟨t.val + 2, by omega⟩) := rfl
  have h3 : finSum (fun t : Fin (k + 4) => f ⟨t.val + 2, by omega⟩) =
      f ⟨2, by omega⟩ + finSum (fun t : Fin (k + 3) => f ⟨t.val + 3, by omega⟩) := rfl
  have h4 : finSum (fun t : Fin (k + 3) => f ⟨t.val + 3, by omega⟩) =
      f ⟨3, by omega⟩ + finSum (fun t : Fin (k + 2) => f ⟨t.val + 4, by omega⟩) := rfl
  have h5 : finSum (fun t : Fin (k + 2) => f ⟨t.val + 4, by omega⟩) =
      f ⟨4, by omega⟩ + finSum (fun t : Fin (k + 1) => f ⟨t.val + 5, by omega⟩) := rfl
  have h6 : finSum (fun t : Fin (k + 1) => f ⟨t.val + 5, by omega⟩) =
      f ⟨5, by omega⟩ + finSum (fun t : Fin k => f ⟨t.val + 6, by omega⟩) := rfl
  rw [h1, h2, h3, h4, h5, h6]
  simp only [finSum, Fin.val_succ, Nat.zero_add, Nat.reduceAdd]
  omega

def skipFin {n : Nat} (j0 : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  if h : i.val < j0.val then
    ⟨i.val, Nat.lt_trans h j0.isLt⟩
  else
    ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩

theorem skipFin_ne {n : Nat} (j0 : Fin (n + 1)) (i : Fin n) : skipFin j0 i ≠ j0 := by
  intro heq
  unfold skipFin at heq
  split at heq
  · next h => exact Nat.ne_of_lt h (congrArg Fin.val heq)
  · next h => have h1 : i.val + 1 = j0.val := congrArg Fin.val heq; omega

theorem skipFin_inj {n : Nat} (j0 : Fin (n + 1)) {i j : Fin n}
    (h : skipFin j0 i = skipFin j0 j) : i = j := by
  unfold skipFin at h
  split at h <;> split at h
  · exact Fin.ext (Fin.mk.inj h)
  · have hv := Fin.mk.inj h; omega
  · have hv := Fin.mk.inj h; omega
  · have hv := Fin.mk.inj h; exact Fin.ext (by omega)

theorem exists_nonzero_or_all_zero {n : Nat} (f : Fin n → Int) :
    (∀ j : Fin n, f j = 0) ∨ (∃ j : Fin n, f j ≠ 0) := by
  induction n with
  | zero => left; intro j; exact Fin.elim0 j
  | succ n ih =>
    by_cases h0 : f ⟨0, Nat.zero_lt_succ n⟩ = 0
    · cases ih (fun j => f j.succ) with
      | inl hall =>
        left; intro j
        cases j using Fin.cases with
        | zero => exact h0
        | succ j' => exact hall j'
      | inr hex =>
        right; rcases hex with ⟨j', hj'⟩; exact ⟨j'.succ, hj'⟩
    · right; exact ⟨⟨0, Nat.zero_lt_succ n⟩, h0⟩

theorem matrix_factor_dim_le {n k : Nat} {d : Int} (hd : d ≠ 0)
    (A : Fin n → Fin k → Int) (B : Fin k → Fin n → Int)
    (hAB : ∀ i j : Fin n, finSum (fun t : Fin k => A i t * B t j) = if i = j then d else 0) :
    n ≤ k := by
  induction k generalizing n d with
  | zero =>
    cases n with
    | zero => exact Nat.le_refl 0
    | succ n' =>
      have h0 := hAB ⟨0, Nat.zero_lt_succ n'⟩ ⟨0, Nat.zero_lt_succ n'⟩
      simp [finSum] at h0; exact absurd h0.symm hd
  | succ k' ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ n' =>
      cases exists_nonzero_or_all_zero (fun j => B ⟨0, Nat.zero_lt_succ k'⟩ j) with
      | inl hall =>
        have hle : n' + 1 ≤ k' := ih hd
          (fun i t => A i t.succ) (fun t j => B t.succ j)
          (fun i j => by
            have hij := hAB i j
            simp only [finSum, hall j, Int.mul_zero, Int.zero_add] at hij
            exact hij)
        exact Nat.le_succ_of_le hle
      | inr hex =>
        rcases hex with ⟨j0, hb0⟩
        let b0 := B ⟨0, Nat.zero_lt_succ k'⟩ j0
        have hbd : b0 * d ≠ 0 := Int.mul_ne_zero hb0 hd
        have hle : n' ≤ k' := ih hbd
          (fun i t => A (skipFin j0 i) t.succ)
          (fun t j => b0 * B t.succ (skipFin j0 j) - B ⟨0, Nat.zero_lt_succ k'⟩ (skipFin j0 j) * B t.succ j0)
          (fun i j => by
            have h1 := hAB (skipFin j0 i) (skipFin j0 j)
            have h2 := hAB (skipFin j0 i) j0
            simp only [finSum] at h1 h2
            have hne : skipFin j0 i ≠ j0 := skipFin_ne j0 i
            simp only [hne, ↓reduceIte] at h2
            have hs1 : finSum (fun t : Fin k' => A (skipFin j0 i) t.succ * B t.succ (skipFin j0 j)) =
                (if skipFin j0 i = skipFin j0 j then d else 0) - A (skipFin j0 i) ⟨0, Nat.zero_lt_succ k'⟩ * B ⟨0, Nat.zero_lt_succ k'⟩ (skipFin j0 j) := by
              grind
            have hs2 : finSum (fun t : Fin k' => A (skipFin j0 i) t.succ * B t.succ j0) =
                0 - A (skipFin j0 i) ⟨0, Nat.zero_lt_succ k'⟩ * b0 := by
              grind
            have hlin : finSum (fun t : Fin k' => A (skipFin j0 i) t.succ * (b0 * B t.succ (skipFin j0 j) - B ⟨0, Nat.zero_lt_succ k'⟩ (skipFin j0 j) * B t.succ j0)) =
                b0 * finSum (fun t : Fin k' => A (skipFin j0 i) t.succ * B t.succ (skipFin j0 j)) -
                B ⟨0, Nat.zero_lt_succ k'⟩ (skipFin j0 j) * finSum (fun t : Fin k' => A (skipFin j0 i) t.succ * B t.succ j0) := by
              rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
              congr 1; funext t; grind
            rw [hlin, hs1, hs2]
            by_cases hij : i = j
            · subst hij; simp only [↓reduceIte]; grind
            · have hns : skipFin j0 i ≠ skipFin j0 j := fun h => hij (skipFin_inj j0 h)
              simp only [hij, hns, ↓reduceIte]; grind)
        exact Nat.succ_le_succ hle

def T_jor3 (a b c : Fin 6) : Int :=
  match a.val, b.val, c.val with
  | 0, 0, 0 => 2
  | 0, 1, 1 => 1
  | 0, 2, 2 => 1
  | 1, 0, 1 => 1
  | 1, 1, 0 => 2
  | 1, 1, 3 => 2
  | 1, 2, 4 => 1
  | 1, 3, 1 => 1
  | 1, 4, 2 => 1
  | 2, 0, 2 => 1
  | 2, 1, 4 => 1
  | 2, 2, 0 => 2
  | 2, 2, 5 => 2
  | 2, 4, 1 => 1
  | 2, 5, 2 => 1
  | 3, 1, 1 => 1
  | 3, 3, 3 => 2
  | 3, 4, 4 => 1
  | 4, 1, 2 => 1
  | 4, 2, 1 => 1
  | 4, 3, 4 => 1
  | 4, 4, 3 => 2
  | 4, 4, 5 => 2
  | 4, 5, 4 => 1
  | 5, 2, 2 => 1
  | 5, 4, 4 => 1
  | 5, 5, 5 => 2
  | _, _, _ => 0

def P_tr0 (k : Fin 5) (a : Fin 6) : Int :=
  match k.val, a.val with
  | 0, 0 => 1
  | 0, 5 => -1
  | 1, 3 => 1
  | 1, 5 => -1
  | 2, 1 => 1
  | 3, 2 => 1
  | 4, 4 => 1
  | _, _ => 0

def wedgeCoeff (k : Fin 5) (ci ri : Fin 10) : Int :=
  match k.val, ci.val, ri.val with
  | 2, 0, 0 => 1
  | 3, 0, 1 => 1
  | 4, 0, 2 => 1
  | 1, 1, 0 => -1
  | 3, 1, 3 => 1
  | 4, 1, 4 => 1
  | 1, 2, 1 => -1
  | 2, 2, 3 => -1
  | 4, 2, 5 => 1
  | 1, 3, 2 => -1
  | 2, 3, 4 => -1
  | 3, 3, 5 => -1
  | 0, 4, 0 => 1
  | 3, 4, 6 => 1
  | 4, 4, 7 => 1
  | 0, 5, 1 => 1
  | 2, 5, 6 => -1
  | 4, 5, 8 => 1
  | 0, 6, 2 => 1
  | 2, 6, 7 => -1
  | 3, 6, 8 => -1
  | 0, 7, 3 => 1
  | 1, 7, 6 => 1
  | 4, 7, 9 => 1
  | 0, 8, 4 => 1
  | 1, 8, 7 => 1
  | 3, 8, 9 => -1
  | 0, 9, 5 => 1
  | 1, 9, 8 => 1
  | 2, 9, 9 => 1
  | _, _, _ => 0

def wedgeAction (u' : Fin 5 → Int) (ri ci : Fin 10) : Int :=
  finSum (fun k : Fin 5 => wedgeCoeff k ci ri * u' k)

def koszulTr0 (T : Fin 6 → Fin 6 → Fin 6 → Int) (r c : Fin 60) : Int :=
  let ri : Fin 10 := ⟨r.val / 6, by omega⟩
  let c_out : Fin 6 := ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩
  let ci : Fin 10 := ⟨c.val / 6, by omega⟩
  let b_in : Fin 6 := ⟨c.val % 6, Nat.mod_lt _ (by decide)⟩
  finSum (fun k : Fin 5 =>
    wedgeCoeff k ci ri * finSum (fun a : Fin 6 => P_tr0 k a * T a b_in c_out))

def subCol (p0 : Fin 5) (t : Fin 6) : Fin 10 :=
  match p0.val, t.val with
  | 0, 0 => ⟨4, by decide⟩
  | 0, 1 => ⟨5, by decide⟩
  | 0, 2 => ⟨6, by decide⟩
  | 0, 3 => ⟨7, by decide⟩
  | 0, 4 => ⟨8, by decide⟩
  | 0, 5 => ⟨9, by decide⟩
  | 1, 0 => ⟨1, by decide⟩
  | 1, 1 => ⟨2, by decide⟩
  | 1, 2 => ⟨3, by decide⟩
  | 1, 3 => ⟨7, by decide⟩
  | 1, 4 => ⟨8, by decide⟩
  | 1, 5 => ⟨9, by decide⟩
  | 2, 0 => ⟨0, by decide⟩
  | 2, 1 => ⟨2, by decide⟩
  | 2, 2 => ⟨3, by decide⟩
  | 2, 3 => ⟨5, by decide⟩
  | 2, 4 => ⟨6, by decide⟩
  | 2, 5 => ⟨9, by decide⟩
  | 3, 0 => ⟨0, by decide⟩
  | 3, 1 => ⟨1, by decide⟩
  | 3, 2 => ⟨3, by decide⟩
  | 3, 3 => ⟨4, by decide⟩
  | 3, 4 => ⟨6, by decide⟩
  | 3, 5 => ⟨8, by decide⟩
  | 4, 0 => ⟨0, by decide⟩
  | 4, 1 => ⟨1, by decide⟩
  | 4, 2 => ⟨2, by decide⟩
  | 4, 3 => ⟨4, by decide⟩
  | 4, 4 => ⟨5, by decide⟩
  | 4, 5 => ⟨7, by decide⟩
  | _, _ => ⟨0, by decide⟩

def rIdx (p0 : Fin 5) (t : Fin 6) (ci : Fin 10) : Fin 5 :=
  match p0.val, t.val, ci.val with
  | 0, 0, 0 => ⟨2, by decide⟩
  | 0, 0, 1 => ⟨1, by decide⟩
  | 0, 0, 4 => ⟨0, by decide⟩
  | 0, 1, 0 => ⟨3, by decide⟩
  | 0, 1, 2 => ⟨1, by decide⟩
  | 0, 1, 5 => ⟨0, by decide⟩
  | 0, 2, 0 => ⟨4, by decide⟩
  | 0, 2, 3 => ⟨1, by decide⟩
  | 0, 2, 6 => ⟨0, by decide⟩
  | 0, 3, 1 => ⟨3, by decide⟩
  | 0, 3, 2 => ⟨2, by decide⟩
  | 0, 3, 7 => ⟨0, by decide⟩
  | 0, 4, 1 => ⟨4, by decide⟩
  | 0, 4, 3 => ⟨2, by decide⟩
  | 0, 4, 8 => ⟨0, by decide⟩
  | 0, 5, 2 => ⟨4, by decide⟩
  | 0, 5, 3 => ⟨3, by decide⟩
  | 0, 5, 9 => ⟨0, by decide⟩
  | 1, 0, 0 => ⟨2, by decide⟩
  | 1, 0, 1 => ⟨1, by decide⟩
  | 1, 0, 4 => ⟨0, by decide⟩
  | 1, 1, 0 => ⟨3, by decide⟩
  | 1, 1, 2 => ⟨1, by decide⟩
  | 1, 1, 5 => ⟨0, by decide⟩
  | 1, 2, 0 => ⟨4, by decide⟩
  | 1, 2, 3 => ⟨1, by decide⟩
  | 1, 2, 6 => ⟨0, by decide⟩
  | 1, 3, 4 => ⟨3, by decide⟩
  | 1, 3, 5 => ⟨2, by decide⟩
  | 1, 3, 7 => ⟨1, by decide⟩
  | 1, 4, 4 => ⟨4, by decide⟩
  | 1, 4, 6 => ⟨2, by decide⟩
  | 1, 4, 8 => ⟨1, by decide⟩
  | 1, 5, 5 => ⟨4, by decide⟩
  | 1, 5, 6 => ⟨3, by decide⟩
  | 1, 5, 9 => ⟨1, by decide⟩
  | 2, 0, 0 => ⟨2, by decide⟩
  | 2, 0, 1 => ⟨1, by decide⟩
  | 2, 0, 4 => ⟨0, by decide⟩
  | 2, 1, 1 => ⟨3, by decide⟩
  | 2, 1, 2 => ⟨2, by decide⟩
  | 2, 1, 7 => ⟨0, by decide⟩
  | 2, 2, 1 => ⟨4, by decide⟩
  | 2, 2, 3 => ⟨2, by decide⟩
  | 2, 2, 8 => ⟨0, by decide⟩
  | 2, 3, 4 => ⟨3, by decide⟩
  | 2, 3, 5 => ⟨2, by decide⟩
  | 2, 3, 7 => ⟨1, by decide⟩
  | 2, 4, 4 => ⟨4, by decide⟩
  | 2, 4, 6 => ⟨2, by decide⟩
  | 2, 4, 8 => ⟨1, by decide⟩
  | 2, 5, 7 => ⟨4, by decide⟩
  | 2, 5, 8 => ⟨3, by decide⟩
  | 2, 5, 9 => ⟨2, by decide⟩
  | 3, 0, 0 => ⟨3, by decide⟩
  | 3, 0, 2 => ⟨1, by decide⟩
  | 3, 0, 5 => ⟨0, by decide⟩
  | 3, 1, 1 => ⟨3, by decide⟩
  | 3, 1, 2 => ⟨2, by decide⟩
  | 3, 1, 7 => ⟨0, by decide⟩
  | 3, 2, 2 => ⟨4, by decide⟩
  | 3, 2, 3 => ⟨3, by decide⟩
  | 3, 2, 9 => ⟨0, by decide⟩
  | 3, 3, 4 => ⟨3, by decide⟩
  | 3, 3, 5 => ⟨2, by decide⟩
  | 3, 3, 7 => ⟨1, by decide⟩
  | 3, 4, 5 => ⟨4, by decide⟩
  | 3, 4, 6 => ⟨3, by decide⟩
  | 3, 4, 9 => ⟨1, by decide⟩
  | 3, 5, 7 => ⟨4, by decide⟩
  | 3, 5, 8 => ⟨3, by decide⟩
  | 3, 5, 9 => ⟨2, by decide⟩
  | 4, 0, 0 => ⟨4, by decide⟩
  | 4, 0, 3 => ⟨1, by decide⟩
  | 4, 0, 6 => ⟨0, by decide⟩
  | 4, 1, 1 => ⟨4, by decide⟩
  | 4, 1, 3 => ⟨2, by decide⟩
  | 4, 1, 8 => ⟨0, by decide⟩
  | 4, 2, 2 => ⟨4, by decide⟩
  | 4, 2, 3 => ⟨3, by decide⟩
  | 4, 2, 9 => ⟨0, by decide⟩
  | 4, 3, 4 => ⟨4, by decide⟩
  | 4, 3, 6 => ⟨2, by decide⟩
  | 4, 3, 8 => ⟨1, by decide⟩
  | 4, 4, 5 => ⟨4, by decide⟩
  | 4, 4, 6 => ⟨3, by decide⟩
  | 4, 4, 9 => ⟨1, by decide⟩
  | 4, 5, 7 => ⟨4, by decide⟩
  | 4, 5, 8 => ⟨3, by decide⟩
  | 4, 5, 9 => ⟨2, by decide⟩
  | _, _, _ => ⟨0, by decide⟩

def rSgn (p0 : Fin 5) (t : Fin 6) (ci : Fin 10) : Int :=
  match p0.val, t.val, ci.val with
  | 0, 0, 0 => 1
  | 0, 0, 1 => -1
  | 0, 0, 4 => 1
  | 0, 1, 0 => 1
  | 0, 1, 2 => -1
  | 0, 1, 5 => 1
  | 0, 2, 0 => 1
  | 0, 2, 3 => -1
  | 0, 2, 6 => 1
  | 0, 3, 1 => 1
  | 0, 3, 2 => -1
  | 0, 3, 7 => 1
  | 0, 4, 1 => 1
  | 0, 4, 3 => -1
  | 0, 4, 8 => 1
  | 0, 5, 2 => 1
  | 0, 5, 3 => -1
  | 0, 5, 9 => 1
  | 1, 0, 0 => -1
  | 1, 0, 1 => 1
  | 1, 0, 4 => -1
  | 1, 1, 0 => -1
  | 1, 1, 2 => 1
  | 1, 1, 5 => -1
  | 1, 2, 0 => -1
  | 1, 2, 3 => 1
  | 1, 2, 6 => -1
  | 1, 3, 4 => 1
  | 1, 3, 5 => -1
  | 1, 3, 7 => 1
  | 1, 4, 4 => 1
  | 1, 4, 6 => -1
  | 1, 4, 8 => 1
  | 1, 5, 5 => 1
  | 1, 5, 6 => -1
  | 1, 5, 9 => 1
  | 2, 0, 0 => 1
  | 2, 0, 1 => -1
  | 2, 0, 4 => 1
  | 2, 1, 1 => -1
  | 2, 1, 2 => 1
  | 2, 1, 7 => -1
  | 2, 2, 1 => -1
  | 2, 2, 3 => 1
  | 2, 2, 8 => -1
  | 2, 3, 4 => -1
  | 2, 3, 5 => 1
  | 2, 3, 7 => -1
  | 2, 4, 4 => -1
  | 2, 4, 6 => 1
  | 2, 4, 8 => -1
  | 2, 5, 7 => 1
  | 2, 5, 8 => -1
  | 2, 5, 9 => 1
  | 3, 0, 0 => 1
  | 3, 0, 2 => -1
  | 3, 0, 5 => 1
  | 3, 1, 1 => 1
  | 3, 1, 2 => -1
  | 3, 1, 7 => 1
  | 3, 2, 2 => -1
  | 3, 2, 3 => 1
  | 3, 2, 9 => -1
  | 3, 3, 4 => 1
  | 3, 3, 5 => -1
  | 3, 3, 7 => 1
  | 3, 4, 5 => -1
  | 3, 4, 6 => 1
  | 3, 4, 9 => -1
  | 3, 5, 7 => -1
  | 3, 5, 8 => 1
  | 3, 5, 9 => -1
  | 4, 0, 0 => 1
  | 4, 0, 3 => -1
  | 4, 0, 6 => 1
  | 4, 1, 1 => 1
  | 4, 1, 3 => -1
  | 4, 1, 8 => 1
  | 4, 2, 2 => 1
  | 4, 2, 3 => -1
  | 4, 2, 9 => 1
  | 4, 3, 4 => 1
  | 4, 3, 6 => -1
  | 4, 3, 8 => 1
  | 4, 4, 5 => 1
  | 4, 4, 6 => -1
  | 4, 4, 9 => 1
  | 4, 5, 7 => 1
  | 4, 5, 8 => -1
  | 4, 5, 9 => 1
  | _, _, _ => 0

def L_wedge (p0 : Fin 5) (u' : Fin 5 → Int) (ri : Fin 10) (t : Fin 6) : Int :=
  wedgeAction u' ri (subCol p0 t)

def R_wedge (p0 : Fin 5) (u' : Fin 5 → Int) (t : Fin 6) (ci : Fin 10) : Int :=
  rSgn p0 t ci * u' (rIdx p0 t ci)

def lhsQuad (p0 : Fin 5) (ri ci : Fin 10) (a b : Fin 5) : Int :=
  if a = p0 then wedgeCoeff b ci ri else 0

def rhsQuad (p0 : Fin 5) (ri ci : Fin 10) (a b : Fin 5) : Int :=
  finSum (fun t : Fin 6 =>
    if rIdx p0 t ci = b then wedgeCoeff a (subCol p0 t) ri * rSgn p0 t ci else 0)

theorem quad_sym_eq : ∀ (p0 : Fin 5) (ri ci : Fin 10) (a b : Fin 5),
    lhsQuad p0 ri ci a b + lhsQuad p0 ri ci b a =
    rhsQuad p0 ri ci a b + rhsQuad p0 ri ci b a := by
  decide

theorem quad_form_eq_of_sym {A B : Fin 5 → Fin 5 → Int}
    (hsym : ∀ a b : Fin 5, A a b + A b a = B a b + B b a) (u' : Fin 5 → Int) :
    finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A a b * (u' a * u' b))) =
    finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B a b * (u' a * u' b))) := by
  have h2 : 2 * finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A a b * (u' a * u' b))) =
      2 * finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B a b * (u' a * u' b))) := by
    have hA : 2 * finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A a b * (u' a * u' b))) =
        finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => (A a b + A b a) * (u' a * u' b))) := by
      have hcomm : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A b a * (u' a * u' b))) =
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A a b * (u' a * u' b))) := by
        rw [finSum_comm]; congr 1; funext a; congr 1; funext b; grind
      have hsplit : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => (A a b + A b a) * (u' a * u' b))) =
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A a b * (u' a * u' b))) +
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => A b a * (u' a * u' b))) := by
        rw [← finSum_add]; congr 1; funext a; rw [← finSum_add]; congr 1; funext b; grind
      rw [hsplit, hcomm]; omega
    have hB : 2 * finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B a b * (u' a * u' b))) =
        finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => (B a b + B b a) * (u' a * u' b))) := by
      have hcomm : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B b a * (u' a * u' b))) =
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B a b * (u' a * u' b))) := by
        rw [finSum_comm]; congr 1; funext a; congr 1; funext b; grind
      have hsplit : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => (B a b + B b a) * (u' a * u' b))) =
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B a b * (u' a * u' b))) +
          finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => B b a * (u' a * u' b))) := by
        rw [← finSum_add]; congr 1; funext a; rw [← finSum_add]; congr 1; funext b; grind
      rw [hsplit, hcomm]; omega
    rw [hA, hB]
    congr 1; funext a; congr 1; funext b; rw [hsym a b]
  omega

theorem finSum_ite_eq5 (p : Fin 5) (f : Fin 5 → Int) :
    finSum (fun a : Fin 5 => if a = p then f a else 0) = f p := by
  cases p with
  | mk v hv =>
    match v, hv with
    | 0, _ => simp [finSum]
    | 1, _ => simp [finSum]
    | 2, _ => simp [finSum]
    | 3, _ => simp [finSum]
    | 4, _ => simp [finSum]

theorem finSum_ite_eq5_sym (p : Fin 5) (f : Fin 5 → Int) :
    finSum (fun a : Fin 5 => if p = a then f a else 0) = f p := by
  have : (fun a : Fin 5 => if p = a then f a else 0) = (fun a : Fin 5 => if a = p then f a else 0) := by
    funext a
    by_cases h : a = p
    · subst h; simp
    · have hne : p ≠ a := Ne.symm h; simp [h, hne]
  rw [this, finSum_ite_eq5]

theorem wedge_factor6_check (p0 : Fin 5) (ri ci : Fin 10) (u' : Fin 5 → Int) :
    u' p0 * wedgeAction u' ri ci =
    finSum (fun t : Fin 6 => L_wedge p0 u' ri t * R_wedge p0 u' t ci) := by
  have hL : u' p0 * wedgeAction u' ri ci =
      finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => lhsQuad p0 ri ci a b * (u' a * u' b))) := by
    have h1 : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => lhsQuad p0 ri ci a b * (u' a * u' b))) =
        finSum (fun a : Fin 5 => if a = p0 then finSum (fun b : Fin 5 => wedgeCoeff b ci ri * (u' a * u' b)) else 0) := by
      congr 1; funext a
      by_cases h : a = p0
      · simp only [lhsQuad, h, ↓reduceIte]
      · simp only [lhsQuad, h, ↓reduceIte, Int.zero_mul, finSum_zero]
    rw [h1, finSum_ite_eq5]
    unfold wedgeAction
    rw [← finSum_mul_left]
    congr 1; funext b; grind
  have hR : finSum (fun t : Fin 6 => L_wedge p0 u' ri t * R_wedge p0 u' t ci) =
      finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => rhsQuad p0 ri ci a b * (u' a * u' b))) := by
    have hstep1 : finSum (fun a : Fin 5 => finSum (fun b : Fin 5 => rhsQuad p0 ri ci a b * (u' a * u' b))) =
        finSum (fun t : Fin 6 =>
          finSum (fun a : Fin 5 =>
            finSum (fun b : Fin 5 =>
              (if rIdx p0 t ci = b then wedgeCoeff a (subCol p0 t) ri * rSgn p0 t ci else 0) * (u' a * u' b)))) := by
      rw [finSum_comm (m := 6) (n := 5)]
      congr 1; funext a
      rw [finSum_comm (m := 6) (n := 5)]
      congr 1; funext b
      unfold rhsQuad
      rw [← finSum_mul_right]
    rw [hstep1]
    congr 1; funext t
    unfold L_wedge R_wedge wedgeAction
    rw [← finSum_mul_right]
    congr 1; funext a
    have hinner : finSum (fun b : Fin 5 =>
        (if rIdx p0 t ci = b then wedgeCoeff a (subCol p0 t) ri * rSgn p0 t ci else 0) * (u' a * u' b)) =
        finSum (fun b : Fin 5 =>
          if rIdx p0 t ci = b then
            (wedgeCoeff a (subCol p0 t) ri * rSgn p0 t ci) * (u' a * u' b)
          else 0) := by
      congr 1; funext b; split <;> simp
    rw [hinner, finSum_ite_eq5_sym]
    grind
  rw [hL, hR]
  exact quad_form_eq_of_sym (quad_sym_eq p0 ri ci) u'

theorem koszulTr0_rank1_factor6 (u v w : Fin 6 → Int) :
    ∃ (c : Int), c ≠ 0 ∧ ∃ (L : Fin 60 → Fin 6 → Int) (R : Fin 6 → Fin 60 → Int),
      ∀ r col : Fin 60,
        c * koszulTr0 (fun a b c_out => u a * v b * w c_out) r col =
        finSum (fun t : Fin 6 => L r t * R t col) := by
  let u' : Fin 5 → Int := fun k => finSum (fun a : Fin 6 => P_tr0 k a * u a)
  have hsep : ∀ r col : Fin 60,
      koszulTr0 (fun a b c_out => u a * v b * w c_out) r col =
      wedgeAction u' ⟨r.val / 6, by omega⟩ ⟨col.val / 6, by omega⟩ *
      (v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩) := by
    intro r col
    dsimp only [koszulTr0, wedgeAction]
    rw [← finSum_mul_right]
    congr 1; funext k
    have hinner : finSum (fun a : Fin 6 => P_tr0 k a * (u a * v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)) =
        u' k * (v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩) := by
      dsimp only [u']
      rw [← finSum_mul_right]
      congr 1; funext a; grind
    rw [hinner]; grind
  cases exists_nonzero_or_all_zero u' with
  | inl hall =>
    refine ⟨1, by decide, fun _ _ => 0, fun _ _ => 0, fun r col => ?_⟩
    rw [hsep r col]
    have hw0 : wedgeAction u' ⟨r.val / 6, by omega⟩ ⟨col.val / 6, by omega⟩ = 0 := by
      dsimp only [wedgeAction]
      have : (fun k : Fin 5 => wedgeCoeff k ⟨col.val / 6, by omega⟩ ⟨r.val / 6, by omega⟩ * u' k) =
             (fun _ : Fin 5 => (0 : Int)) := by
        funext k; rw [hall k]; grind
      rw [this, finSum_zero]
    rw [hw0]; simp [finSum_zero]
  | inr hex =>
    rcases hex with ⟨p0, hp0⟩
    refine ⟨u' p0, hp0,
      fun r t => L_wedge p0 u' ⟨r.val / 6, by omega⟩ t * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩,
      fun t col => R_wedge p0 u' t ⟨col.val / 6, by omega⟩ * v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩,
      fun r col => ?_⟩
    rw [hsep r col]
    have hwf := wedge_factor6_check p0 ⟨r.val / 6, by omega⟩ ⟨col.val / 6, by omega⟩ u'
    have hmul : u' p0 * (wedgeAction u' ⟨r.val / 6, by omega⟩ ⟨col.val / 6, by omega⟩ *
        (v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)) =
        (u' p0 * wedgeAction u' ⟨r.val / 6, by omega⟩ ⟨col.val / 6, by omega⟩) *
        (v ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * w ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩) := by grind
    rw [hmul, hwf, ← finSum_mul_right]
    congr 1; funext t; grind

theorem koszulTr0_linear_sum {R : Nat} (U V W : Fin R → Fin 6 → Int) (r col : Fin 60) :
    koszulTr0 (fun a b c => finSum (fun i : Fin R => U i a * V i b * W i c)) r col =
    finSum (fun i : Fin R => koszulTr0 (fun a b c => U i a * V i b * W i c) r col) := by
  dsimp only [koszulTr0]
  rw [finSum_comm (m := R) (n := 5)]
  congr 1; funext k
  have h1 : finSum (fun a : Fin 6 => P_tr0 k a * finSum (fun i : Fin R => U i a * V i ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * W i ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)) =
      finSum (fun i : Fin R => finSum (fun a : Fin 6 => P_tr0 k a * (U i a * V i ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * W i ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩))) := by
    have hpush : finSum (fun a : Fin 6 => P_tr0 k a * finSum (fun i : Fin R => U i a * V i ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * W i ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)) =
        finSum (fun a : Fin 6 => finSum (fun i : Fin R => P_tr0 k a * (U i a * V i ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ * W i ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩))) := by
      congr 1; funext a; rw [← finSum_mul_left]
    rw [hpush, finSum_comm (m := 6) (n := R)]
  rw [h1, ← finSum_mul_left]

theorem koszulTr0_scale (d : Int) (T : Fin 6 → Fin 6 → Fin 6 → Int) (r col : Fin 60) :
    koszulTr0 (fun a b c => d * T a b c) r col = d * koszulTr0 T r col := by
  dsimp only [koszulTr0]
  rw [← finSum_mul_left]
  congr 1; funext k
  have h1 : finSum (fun a : Fin 6 => P_tr0 k a * (d * T a ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩)) =
      d * finSum (fun a : Fin 6 => P_tr0 k a * T a ⟨col.val % 6, Nat.mod_lt _ (by decide)⟩ ⟨r.val % 6, Nat.mod_lt _ (by decide)⟩) := by
    rw [← finSum_mul_left]; congr 1; funext a; grind
  rw [h1]; grind

theorem koszulTr0_decomp_factor {R : Nat} (U V W : Fin R → Fin 6 → Int) :
    ∃ (c : Int), c ≠ 0 ∧ ∃ (L : Fin 60 → Fin (6 * R) → Int) (Rm : Fin (6 * R) → Fin 60 → Int),
      ∀ r col : Fin 60,
        c * koszulTr0 (fun a b c_out => finSum (fun i : Fin R => U i a * V i b * W i c_out)) r col =
        finSum (fun t : Fin (6 * R) => L r t * Rm t col) := by
  induction R with
  | zero =>
    refine ⟨1, by decide, fun _ t => Fin.elim0 t, fun t _ => Fin.elim0 t, fun r col => ?_⟩
    rw [koszulTr0_linear_sum]; simp [finSum]
  | succ R' ih =>
    rcases koszulTr0_rank1_factor6 (U ⟨0, Nat.zero_lt_succ R'⟩) (V ⟨0, Nat.zero_lt_succ R'⟩) (W ⟨0, Nat.zero_lt_succ R'⟩) with
      ⟨c0, hc0, L0, R0, h0⟩
    rcases ih (fun i => U i.succ) (fun i => V i.succ) (fun i => W i.succ) with
      ⟨c1, hc1, L1, R1, h1⟩
    refine ⟨c0 * c1, Int.mul_ne_zero hc0 hc1,
      fun r t => if h : t.val < 6 then c1 * L0 r ⟨t.val, h⟩ else c0 * L1 r ⟨t.val - 6, by omega⟩,
      fun t col => if h : t.val < 6 then R0 ⟨t.val, h⟩ col else R1 ⟨t.val - 6, by omega⟩ col,
      fun r col => ?_⟩
    dsimp only
    have hsum : koszulTr0 (fun a b c_out => finSum (fun i : Fin (R' + 1) => U i a * V i b * W i c_out)) r col =
        koszulTr0 (fun a b c_out => U ⟨0, Nat.zero_lt_succ R'⟩ a * V ⟨0, Nat.zero_lt_succ R'⟩ b * W ⟨0, Nat.zero_lt_succ R'⟩ c_out) r col +
        koszulTr0 (fun a b c_out => finSum (fun i : Fin R' => U i.succ a * V i.succ b * W i.succ c_out)) r col := by
      rw [koszulTr0_linear_sum, koszulTr0_linear_sum]; rfl
    rw [hsum]
    have hmul : (c0 * c1) * (koszulTr0 (fun a b c_out => U ⟨0, Nat.zero_lt_succ R'⟩ a * V ⟨0, Nat.zero_lt_succ R'⟩ b * W ⟨0, Nat.zero_lt_succ R'⟩ c_out) r col +
        koszulTr0 (fun a b c_out => finSum (fun i : Fin R' => U i.succ a * V i.succ b * W i.succ c_out)) r col) =
        c1 * (c0 * koszulTr0 (fun a b c_out => U ⟨0, Nat.zero_lt_succ R'⟩ a * V ⟨0, Nat.zero_lt_succ R'⟩ b * W ⟨0, Nat.zero_lt_succ R'⟩ c_out) r col) +
        c0 * (c1 * koszulTr0 (fun a b c_out => finSum (fun i : Fin R' => U i.succ a * V i.succ b * W i.succ c_out)) r col) := by
      grind
    rw [hmul, h0 r col, h1 r col, ← finSum_mul_left, ← finSum_mul_left]
    rw [finSum_add_6 (6 * R')]
    congr 1
    · congr 1; funext t
      have ht : t.val < 6 := t.isLt
      simp only [ht, ↓reduceDIte]; grind
    · congr 1; funext t
      have ht : ¬ (t.val + 6 < 6) := by omega
      simp only [ht, ↓reduceDIte]
      have hsub : t.val + 6 - 6 = t.val := by omega
      have hfin : (⟨t.val + 6 - 6, by omega⟩ : Fin (6 * R')) = t := Fin.ext hsub
      rw [hfin]; grind

def pivRow (i : Fin 55) : Fin 60 := (if i.val < 27 then (if i.val < 13 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then ⟨0, by decide⟩ else (if i.val < 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩)) else (if i.val < 4 then ⟨3, by decide⟩ else (if i.val < 5 then ⟨4, by decide⟩ else ⟨5, by decide⟩))) else (if i.val < 9 then (if i.val < 7 then ⟨6, by decide⟩ else (if i.val < 8 then ⟨7, by decide⟩ else ⟨8, by decide⟩)) else (if i.val < 11 then (if i.val < 10 then ⟨9, by decide⟩ else ⟨10, by decide⟩) else (if i.val < 12 then ⟨11, by decide⟩ else ⟨12, by decide⟩)))) else (if i.val < 20 then (if i.val < 16 then (if i.val < 14 then ⟨13, by decide⟩ else (if i.val < 15 then ⟨14, by decide⟩ else ⟨15, by decide⟩)) else (if i.val < 18 then (if i.val < 17 then ⟨16, by decide⟩ else ⟨17, by decide⟩) else (if i.val < 19 then ⟨18, by decide⟩ else ⟨19, by decide⟩))) else (if i.val < 23 then (if i.val < 21 then ⟨20, by decide⟩ else (if i.val < 22 then ⟨21, by decide⟩ else ⟨22, by decide⟩)) else (if i.val < 25 then (if i.val < 24 then ⟨23, by decide⟩ else ⟨24, by decide⟩) else (if i.val < 26 then ⟨25, by decide⟩ else ⟨26, by decide⟩))))) else (if i.val < 41 then (if i.val < 34 then (if i.val < 30 then (if i.val < 28 then ⟨27, by decide⟩ else (if i.val < 29 then ⟨28, by decide⟩ else ⟨29, by decide⟩)) else (if i.val < 32 then (if i.val < 31 then ⟨30, by decide⟩ else ⟨31, by decide⟩) else (if i.val < 33 then ⟨32, by decide⟩ else ⟨33, by decide⟩))) else (if i.val < 37 then (if i.val < 35 then ⟨34, by decide⟩ else (if i.val < 36 then ⟨35, by decide⟩ else ⟨36, by decide⟩)) else (if i.val < 39 then (if i.val < 38 then ⟨37, by decide⟩ else ⟨38, by decide⟩) else (if i.val < 40 then ⟨39, by decide⟩ else ⟨40, by decide⟩)))) else (if i.val < 48 then (if i.val < 44 then (if i.val < 42 then ⟨42, by decide⟩ else (if i.val < 43 then ⟨43, by decide⟩ else ⟨44, by decide⟩)) else (if i.val < 46 then (if i.val < 45 then ⟨45, by decide⟩ else ⟨46, by decide⟩) else (if i.val < 47 then ⟨48, by decide⟩ else ⟨49, by decide⟩))) else (if i.val < 51 then (if i.val < 49 then ⟨50, by decide⟩ else (if i.val < 50 then ⟨51, by decide⟩ else ⟨52, by decide⟩)) else (if i.val < 53 then (if i.val < 52 then ⟨54, by decide⟩ else ⟨55, by decide⟩) else (if i.val < 54 then ⟨56, by decide⟩ else ⟨58, by decide⟩))))))
def pivCol (j : Fin 55) : Fin 60 := (if j.val < 27 then (if j.val < 13 then (if j.val < 6 then (if j.val < 3 then (if j.val < 1 then ⟨0, by decide⟩ else (if j.val < 2 then ⟨1, by decide⟩ else ⟨2, by decide⟩)) else (if j.val < 4 then ⟨3, by decide⟩ else (if j.val < 5 then ⟨4, by decide⟩ else ⟨5, by decide⟩))) else (if j.val < 9 then (if j.val < 7 then ⟨6, by decide⟩ else (if j.val < 8 then ⟨7, by decide⟩ else ⟨8, by decide⟩)) else (if j.val < 11 then (if j.val < 10 then ⟨9, by decide⟩ else ⟨10, by decide⟩) else (if j.val < 12 then ⟨11, by decide⟩ else ⟨12, by decide⟩)))) else (if j.val < 20 then (if j.val < 16 then (if j.val < 14 then ⟨13, by decide⟩ else (if j.val < 15 then ⟨14, by decide⟩ else ⟨15, by decide⟩)) else (if j.val < 18 then (if j.val < 17 then ⟨16, by decide⟩ else ⟨17, by decide⟩) else (if j.val < 19 then ⟨18, by decide⟩ else ⟨19, by decide⟩))) else (if j.val < 23 then (if j.val < 21 then ⟨20, by decide⟩ else (if j.val < 22 then ⟨21, by decide⟩ else ⟨23, by decide⟩)) else (if j.val < 25 then (if j.val < 24 then ⟨24, by decide⟩ else ⟨25, by decide⟩) else (if j.val < 26 then ⟨26, by decide⟩ else ⟨27, by decide⟩))))) else (if j.val < 41 then (if j.val < 34 then (if j.val < 30 then (if j.val < 28 then ⟨28, by decide⟩ else (if j.val < 29 then ⟨29, by decide⟩ else ⟨30, by decide⟩)) else (if j.val < 32 then (if j.val < 31 then ⟨31, by decide⟩ else ⟨32, by decide⟩) else (if j.val < 33 then ⟨33, by decide⟩ else ⟨34, by decide⟩))) else (if j.val < 37 then (if j.val < 35 then ⟨35, by decide⟩ else (if j.val < 36 then ⟨36, by decide⟩ else ⟨37, by decide⟩)) else (if j.val < 39 then (if j.val < 38 then ⟨38, by decide⟩ else ⟨39, by decide⟩) else (if j.val < 40 then ⟨41, by decide⟩ else ⟨42, by decide⟩)))) else (if j.val < 48 then (if j.val < 44 then (if j.val < 42 then ⟨43, by decide⟩ else (if j.val < 43 then ⟨44, by decide⟩ else ⟨45, by decide⟩)) else (if j.val < 46 then (if j.val < 45 then ⟨46, by decide⟩ else ⟨47, by decide⟩) else (if j.val < 47 then ⟨48, by decide⟩ else ⟨49, by decide⟩))) else (if j.val < 51 then (if j.val < 49 then ⟨50, by decide⟩ else (if j.val < 50 then ⟨51, by decide⟩ else ⟨53, by decide⟩)) else (if j.val < 53 then (if j.val < 52 then ⟨54, by decide⟩ else ⟨55, by decide⟩) else (if j.val < 54 then ⟨57, by decide⟩ else ⟨59, by decide⟩))))))
def Q_row_0 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 6 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 6)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then -6 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 6))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else -6) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else -6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_1 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 0)) else (if j < 4 then 1 else (if j < 5 then 0 else -1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 2 else 0)) else (if j < 32 then (if j < 31 then 1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 1 else 0)) else (if j < 53 then (if j < 52 then 0 else -2) else (if j < 54 then 0 else 0))))))
def Q_row_2 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -1 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 2 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_3 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 6 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else -6)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 6 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 6))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 6) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else -6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else -6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_4 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 1)) else (if j < 18 then (if j < 17 then 0 else 1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -1 else 0)) else (if j < 25 then (if j < 24 then -1 else 0) else (if j < 26 then -2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then -2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -2))))))
def Q_row_5 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then -6 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 6)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 6 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else -6))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else -6) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_6 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 0)) else (if j < 4 then -4 else (if j < 5 then 0 else -2))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 12 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -8 else 0)) else (if j < 32 then (if j < 31 then 2 else 0) else (if j < 33 then 0 else 6))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -4) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 2 else 0)) else (if j < 53 then (if j < 52 then 0 else -4) else (if j < 54 then 0 else 0))))))
def Q_row_7 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 12))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_8 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 8)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then -4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 1 else 0)) else (if j < 25 then (if j < 24 then 1 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_9 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 0)) else (if j < 4 then -5 else (if j < 5 then 0 else -1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 2 else 0)) else (if j < 32 then (if j < 31 then 1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 1 else 0)) else (if j < 53 then (if j < 52 then 0 else -2) else (if j < 54 then 0 else 0))))))
def Q_row_10 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 5 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_11 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then -2 else (if j < 2 then 0 else 0)) else (if j < 4 then 4 else (if j < 5 then 0 else 2))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 8 else 0)) else (if j < 32 then (if j < 31 then -2 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 4) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -2 else 0)) else (if j < 53 then (if j < 52 then 0 else 4) else (if j < 54 then 0 else 0))))))
def Q_row_12 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 6 else 0))) else (if j < 9 then (if j < 7 then 3 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 3 else 0) else (if j < 12 then 3 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -18 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else -12))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 3) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 9 else (if j < 29 then 0 else -3)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -6 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 6 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -12 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 6)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 6 else 0))))))
def Q_row_13 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -6 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_14 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 12) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else -6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else -6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then -3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_15 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -6 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_16 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 6))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_17 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 5 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -1 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 10 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_18 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 8)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then -4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 4)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 2)) else (if j < 18 then (if j < 17 then 0 else -4) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -2 else 0)) else (if j < 25 then (if j < 24 then -2 else 0) else (if j < 26 then -4 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -8 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 2 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 8 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -4))))))
def Q_row_19 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -1 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_20 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then -1 else (if j < 2 then 0 else 0)) else (if j < 4 then -1 else (if j < 5 then 0 else 1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 8 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -2 else 0)) else (if j < 32 then (if j < 31 then -1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -1 else 0)) else (if j < 53 then (if j < 52 then 0 else 2) else (if j < 54 then 0 else 0))))))
def Q_row_21 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -5)) else (if j < 18 then (if j < 17 then 0 else 1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -1 else 0)) else (if j < 25 then (if j < 24 then -1 else 0) else (if j < 26 then -2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then -2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -2))))))
def Q_row_22 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -8)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -4)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -2)) else (if j < 18 then (if j < 17 then 0 else 4) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -4 else 0)) else (if j < 25 then (if j < 24 then 2 else 0) else (if j < 26 then 4 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -4 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -2 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then -8 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 4))))))
def Q_row_23 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 5 else (if j < 2 then 0 else 0)) else (if j < 4 then -1 else (if j < 5 then 0 else 1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -2 else 0)) else (if j < 32 then (if j < 31 then -1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -1 else 0)) else (if j < 53 then (if j < 52 then 0 else 2) else (if j < 54 then 0 else 0))))))
def Q_row_24 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then -3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_25 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 8 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -5 else 0)) else (if j < 25 then (if j < 24 then 1 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 6)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_26 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 0)) else (if j < 4 then -4 else (if j < 5 then 0 else 4))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -8 else 0)) else (if j < 32 then (if j < 31 then 2 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -4) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 12) else (if j < 47 then -6 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 2 else 0)) else (if j < 53 then (if j < 52 then 0 else -4) else (if j < 54 then 0 else 0))))))
def Q_row_27 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then -10 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -1 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 2 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_28 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then -2 else (if j < 2 then 0 else 0)) else (if j < 4 then 4 else (if j < 5 then 0 else -4))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 8 else 0)) else (if j < 32 then (if j < 31 then -2 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 4) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -2 else 0)) else (if j < 53 then (if j < 52 then 0 else 4) else (if j < 54 then 0 else 0))))))
def Q_row_29 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then -2 else 0))) else (if j < 9 then (if j < 7 then 5 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 1 else 0) else (if j < 12 then -1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 1 else (if j < 29 then 0 else -1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then -2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -2 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else -2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 2 else 0))))))
def Q_row_30 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 8 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -5 else 0)) else (if j < 25 then (if j < 24 then 1 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_31 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else -6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then -3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_32 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then -4 else 0))) else (if j < 9 then (if j < 7 then -2 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -4 else 0) else (if j < 12 then 4 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 2) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 2 else (if j < 29 then 0 else -2)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -8 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then -4 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 8)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 4 else 0))))))
def Q_row_33 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 0)) else (if j < 4 then 1 else (if j < 5 then 0 else -1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 2 else 0)) else (if j < 32 then (if j < 31 then 1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 1 else 0)) else (if j < 53 then (if j < 52 then 0 else -2) else (if j < 54 then 0 else 0))))))
def Q_row_34 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 4 else 0))) else (if j < 9 then (if j < 7 then 2 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 4 else 0) else (if j < 12 then -4 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -2) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -2 else (if j < 29 then 0 else 2)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 8 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 4 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -2 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 4)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -4 else 0))))))
def Q_row_35 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 6)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_36 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -6 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_37 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then -6 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_38 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 12 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -3)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -3)) else (if j < 18 then (if j < 17 then 0 else -3) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -9 else 0)) else (if j < 25 then (if j < 24 then -3 else 0) else (if j < 26 then 6 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -6 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 6)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 3 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then -12 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 6 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -6))))))
def Q_row_39 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 8 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -5)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -5 else 0)) else (if j < 25 then (if j < 24 then 1 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then -10 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_40 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -8)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else -1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 1)) else (if j < 18 then (if j < 17 then 0 else 1) else (if j < 19 then 6 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -7 else 0)) else (if j < 25 then (if j < 24 then -1 else 0) else (if j < 26 then -2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then -2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -2))))))
def Q_row_41 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 4 else 0))) else (if j < 9 then (if j < 7 then 2 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -2 else 0) else (if j < 12 then 2 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -12 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 4) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 4 else (if j < 29 then 0 else -4)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -4 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 4 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -8 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 4)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 8 else 0))))))
def Q_row_42 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 2 else (if j < 2 then 0 else 0)) else (if j < 4 then 2 else (if j < 5 then 0 else -2))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 4 else 0)) else (if j < 32 then (if j < 31 then -4 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else -4) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -4 else 0)) else (if j < 53 then (if j < 52 then 0 else 8) else (if j < 54 then 0 else 0))))))
def Q_row_43 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else -4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 8 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -5 else 0)) else (if j < 25 then (if j < 24 then 1 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 5 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_44 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else -12)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 12))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else -12) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else -6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_45 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 8)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then -4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 1)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -1)) else (if j < 18 then (if j < 17 then 0 else -1) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 1 else 0)) else (if j < 25 then (if j < 24 then -5 else 0) else (if j < 26 then 2 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -2 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then -1 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 2 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else 2))))))
def Q_row_46 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 5) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then -1 else (if j < 29 then 0 else 1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_47 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 4)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 4 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 2)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else -2)) else (if j < 18 then (if j < 17 then 0 else -2) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then -4 else 0)) else (if j < 25 then (if j < 24 then -4 else 0) else (if j < 26 then 4 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then -4 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 4 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 4 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 0 else -8))))))
def Q_row_48 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else -6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then -3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_49 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 10 else 0))) else (if j < 9 then (if j < 7 then -1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 1 else 0) else (if j < 12 then -1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 1 else (if j < 29 then 0 else -1)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then -2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -8 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 6 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else -2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then 2 else 0))))))
def Q_row_50 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 2 else 0))) else (if j < 9 then (if j < 7 then 1 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then -1 else 0) else (if j < 12 then 1 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then -6 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else -1) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 5 else (if j < 29 then 0 else -5)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then -2 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 2 else 0) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then -4 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 2)) else (if j < 53 then (if j < 52 then 0 else 0) else (if j < 54 then -2 else 0))))))
def Q_row_51 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then -1 else (if j < 2 then 0 else 0)) else (if j < 4 then -1 else (if j < 5 then 0 else 1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else -4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 8 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -2 else 0)) else (if j < 32 then (if j < 31 then 5 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then -1 else 0)) else (if j < 53 then (if j < 52 then 0 else 2) else (if j < 54 then 0 else 0))))))
def Q_row_52 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 0 else (if j < 2 then 0 else 0)) else (if j < 4 then 0 else (if j < 5 then 0 else 0))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 0) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then 0 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 0 else 0)) else (if j < 32 then (if j < 31 then 0 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 0) else (if j < 40 then 0 else 6)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else -6)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 6))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 0 else 0)) else (if j < 53 then (if j < 52 then 3 else 0) else (if j < 54 then 0 else 0))))))
def Q_row_53 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then -1 else (if j < 2 then 0 else 0)) else (if j < 4 then -1 else (if j < 5 then 0 else 1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 8) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -4 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then -2 else 0)) else (if j < 32 then (if j < 31 then -1 else 0) else (if j < 33 then 0 else 0))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then 0 else 0)) else (if j < 39 then (if j < 38 then 0 else 2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 5 else 0)) else (if j < 53 then (if j < 52 then 0 else 2) else (if j < 54 then 0 else 0))))))
def Q_row_54 (j : Nat) : Int := (if j < 27 then (if j < 13 then (if j < 6 then (if j < 3 then (if j < 1 then 1 else (if j < 2 then 0 else 0)) else (if j < 4 then 1 else (if j < 5 then 0 else -1))) else (if j < 9 then (if j < 7 then 0 else (if j < 8 then 0 else 0)) else (if j < 11 then (if j < 10 then 0 else 4) else (if j < 12 then 0 else 0)))) else (if j < 20 then (if j < 16 then (if j < 14 then 0 else (if j < 15 then -8 else 0)) else (if j < 18 then (if j < 17 then 0 else 0) else (if j < 19 then 0 else 0))) else (if j < 23 then (if j < 21 then 0 else (if j < 22 then 0 else 0)) else (if j < 25 then (if j < 24 then 0 else 0) else (if j < 26 then 0 else 0))))) else (if j < 41 then (if j < 34 then (if j < 30 then (if j < 28 then 0 else (if j < 29 then 2 else 0)) else (if j < 32 then (if j < 31 then 1 else 0) else (if j < 33 then 0 else 6))) else (if j < 37 then (if j < 35 then 0 else (if j < 36 then -6 else 0)) else (if j < 39 then (if j < 38 then 0 else -2) else (if j < 40 then 0 else 0)))) else (if j < 48 then (if j < 44 then (if j < 42 then 0 else (if j < 43 then 0 else 0)) else (if j < 46 then (if j < 45 then 0 else 0) else (if j < 47 then 0 else 0))) else (if j < 51 then (if j < 49 then 0 else (if j < 50 then 1 else 0)) else (if j < 53 then (if j < 52 then 0 else -2) else (if j < 54 then 0 else 0))))))
def Q_mat (t j : Fin 55) : Int := (if t.val < 27 then (if t.val < 13 then (if t.val < 6 then (if t.val < 3 then (if t.val < 1 then Q_row_0 j.val else (if t.val < 2 then Q_row_1 j.val else Q_row_2 j.val)) else (if t.val < 4 then Q_row_3 j.val else (if t.val < 5 then Q_row_4 j.val else Q_row_5 j.val))) else (if t.val < 9 then (if t.val < 7 then Q_row_6 j.val else (if t.val < 8 then Q_row_7 j.val else Q_row_8 j.val)) else (if t.val < 11 then (if t.val < 10 then Q_row_9 j.val else Q_row_10 j.val) else (if t.val < 12 then Q_row_11 j.val else Q_row_12 j.val)))) else (if t.val < 20 then (if t.val < 16 then (if t.val < 14 then Q_row_13 j.val else (if t.val < 15 then Q_row_14 j.val else Q_row_15 j.val)) else (if t.val < 18 then (if t.val < 17 then Q_row_16 j.val else Q_row_17 j.val) else (if t.val < 19 then Q_row_18 j.val else Q_row_19 j.val))) else (if t.val < 23 then (if t.val < 21 then Q_row_20 j.val else (if t.val < 22 then Q_row_21 j.val else Q_row_22 j.val)) else (if t.val < 25 then (if t.val < 24 then Q_row_23 j.val else Q_row_24 j.val) else (if t.val < 26 then Q_row_25 j.val else Q_row_26 j.val))))) else (if t.val < 41 then (if t.val < 34 then (if t.val < 30 then (if t.val < 28 then Q_row_27 j.val else (if t.val < 29 then Q_row_28 j.val else Q_row_29 j.val)) else (if t.val < 32 then (if t.val < 31 then Q_row_30 j.val else Q_row_31 j.val) else (if t.val < 33 then Q_row_32 j.val else Q_row_33 j.val))) else (if t.val < 37 then (if t.val < 35 then Q_row_34 j.val else (if t.val < 36 then Q_row_35 j.val else Q_row_36 j.val)) else (if t.val < 39 then (if t.val < 38 then Q_row_37 j.val else Q_row_38 j.val) else (if t.val < 40 then Q_row_39 j.val else Q_row_40 j.val)))) else (if t.val < 48 then (if t.val < 44 then (if t.val < 42 then Q_row_41 j.val else (if t.val < 43 then Q_row_42 j.val else Q_row_43 j.val)) else (if t.val < 46 then (if t.val < 45 then Q_row_44 j.val else Q_row_45 j.val) else (if t.val < 47 then Q_row_46 j.val else Q_row_47 j.val))) else (if t.val < 51 then (if t.val < 49 then Q_row_48 j.val else (if t.val < 50 then Q_row_49 j.val else Q_row_50 j.val)) else (if t.val < 53 then (if t.val < 52 then Q_row_51 j.val else Q_row_52 j.val) else (if t.val < 54 then Q_row_53 j.val else Q_row_54 j.val))))))
def S_nz (i : Fin 55) : List (Fin 55 × Int) := (if i.val < 27 then (if i.val < 13 then (if i.val < 6 then (if i.val < 3 then (if i.val < 1 then [(⟨1, by decide⟩, 2), (⟨23, by decide⟩, 2)] else (if i.val < 2 then [(⟨0, by decide⟩, 1), (⟨3, by decide⟩, 1), (⟨7, by decide⟩, -1), (⟨24, by decide⟩, 1)] else [(⟨4, by decide⟩, 1), (⟨8, by decide⟩, 1)])) else (if i.val < 4 then [(⟨1, by decide⟩, 2), (⟨9, by decide⟩, -2)] else (if i.val < 5 then [(⟨2, by decide⟩, 1), (⟨27, by decide⟩, -1)] else [(⟨11, by decide⟩, 2), (⟨28, by decide⟩, -2)]))) else (if i.val < 9 then (if i.val < 7 then [(⟨2, by decide⟩, 2), (⟨29, by decide⟩, 2)] else (if i.val < 8 then [(⟨4, by decide⟩, 1), (⟨13, by decide⟩, -1), (⟨30, by decide⟩, 1)] else [(⟨0, by decide⟩, 1), (⟨5, by decide⟩, 1), (⟨14, by decide⟩, 1)])) else (if i.val < 11 then (if i.val < 10 then [(⟨15, by decide⟩, -2)] else [(⟨1, by decide⟩, 1), (⟨33, by decide⟩, -1)]) else (if i.val < 12 then [(⟨2, by decide⟩, 2), (⟨17, by decide⟩, 2), (⟨34, by decide⟩, -2)] else [(⟨35, by decide⟩, 2)])))) else (if i.val < 20 then (if i.val < 16 then (if i.val < 14 then [(⟨2, by decide⟩, 1), (⟨19, by decide⟩, -1), (⟨36, by decide⟩, 1)] else (if i.val < 15 then [(⟨1, by decide⟩, 1), (⟨20, by decide⟩, 1)] else [(⟨4, by decide⟩, 2), (⟨21, by decide⟩, -2)])) else (if i.val < 18 then (if i.val < 17 then [(⟨3, by decide⟩, 1), (⟨5, by decide⟩, 1)] else [(⟨4, by decide⟩, 2), (⟨22, by decide⟩, 2), (⟨39, by decide⟩, -2)]) else (if i.val < 19 then [(⟨8, by decide⟩, 2), (⟨13, by decide⟩, -2), (⟨40, by decide⟩, 2)] else [(⟨10, by decide⟩, 1), (⟨12, by decide⟩, -1), (⟨15, by decide⟩, -1), (⟨41, by decide⟩, 1)]))) else (if i.val < 23 then (if i.val < 21 then [(⟨6, by decide⟩, 1), (⟨11, by decide⟩, 1), (⟨16, by decide⟩, -1)] else (if i.val < 22 then [(⟨13, by decide⟩, -2)] else [(⟨7, by decide⟩, 1), (⟨14, by decide⟩, -1), (⟨44, by decide⟩, -1)])) else (if i.val < 25 then (if i.val < 24 then [(⟨8, by decide⟩, 2), (⟨45, by decide⟩, -2)] else [(⟨19, by decide⟩, -2), (⟨46, by decide⟩, 2)]) else (if i.val < 26 then [(⟨8, by decide⟩, 1), (⟨18, by decide⟩, -1), (⟨21, by decide⟩, -1), (⟨47, by decide⟩, 1)] else [(⟨7, by decide⟩, 1)]))))) else (if i.val < 41 then (if i.val < 34 then (if i.val < 30 then (if i.val < 28 then [(⟨10, by decide⟩, 2), (⟨19, by decide⟩, -2)] else (if i.val < 29 then [(⟨9, by decide⟩, 1), (⟨11, by decide⟩, 1), (⟨20, by decide⟩, -1)] else [(⟨10, by decide⟩, 2), (⟨50, by decide⟩, -2)])) else (if i.val < 32 then (if i.val < 31 then [(⟨20, by decide⟩, -2), (⟨51, by decide⟩, 2)] else [(⟨14, by decide⟩, 1), (⟨52, by decide⟩, 1)]) else (if i.val < 33 then [(⟨13, by decide⟩, 1), (⟨18, by decide⟩, -1), (⟨22, by decide⟩, -1)] else [(⟨16, by decide⟩, 2)]))) else (if i.val < 37 then (if i.val < 35 then [(⟨15, by decide⟩, 1), (⟨17, by decide⟩, 1), (⟨19, by decide⟩, -1)] else (if i.val < 36 then [(⟨16, by decide⟩, 2), (⟨20, by decide⟩, -2), (⟨54, by decide⟩, -2)] else [(⟨25, by decide⟩, 2), (⟨30, by decide⟩, -2)])) else (if i.val < 39 then (if i.val < 38 then [(⟨27, by decide⟩, 1), (⟨29, by decide⟩, -1), (⟨32, by decide⟩, -1), (⟨41, by decide⟩, 1)] else [(⟨23, by decide⟩, 1), (⟨28, by decide⟩, 1), (⟨33, by decide⟩, -1), (⟨42, by decide⟩, -1)]) else (if i.val < 40 then [(⟨30, by decide⟩, -2), (⟨43, by decide⟩, 2)] else [(⟨24, by decide⟩, 1), (⟨31, by decide⟩, -1)])))) else (if i.val < 48 then (if i.val < 44 then (if i.val < 42 then [(⟨36, by decide⟩, -2)] else (if i.val < 43 then [(⟨25, by decide⟩, 1), (⟨35, by decide⟩, -1), (⟨38, by decide⟩, -1), (⟨47, by decide⟩, 1)] else [(⟨24, by decide⟩, 1), (⟨48, by decide⟩, -1)])) else (if i.val < 46 then (if i.val < 45 then [(⟨27, by decide⟩, 2), (⟨36, by decide⟩, -2), (⟨49, by decide⟩, 2)] else [(⟨26, by decide⟩, 1), (⟨28, by decide⟩, 1), (⟨37, by decide⟩, -1)]) else (if i.val < 47 then [(⟨37, by decide⟩, -2)] else [(⟨31, by decide⟩, 1), (⟨52, by decide⟩, 1)]))) else (if i.val < 51 then (if i.val < 49 then [(⟨30, by decide⟩, 1), (⟨35, by decide⟩, -1), (⟨39, by decide⟩, -1)] else (if i.val < 50 then [(⟨33, by decide⟩, 2), (⟨53, by decide⟩, 2)] else [(⟨32, by decide⟩, 1), (⟨34, by decide⟩, 1), (⟨36, by decide⟩, -1)])) else (if i.val < 53 then (if i.val < 52 then [(⟨48, by decide⟩, -2), (⟨52, by decide⟩, 2)] else [(⟨42, by decide⟩, 1), (⟨51, by decide⟩, 1), (⟨53, by decide⟩, 1)]) else (if i.val < 54 then [(⟨41, by decide⟩, 1), (⟨46, by decide⟩, -1), (⟨50, by decide⟩, -1)] else [(⟨43, by decide⟩, 1), (⟨45, by decide⟩, 1), (⟨47, by decide⟩, -1)]))))))

def listSum {α : Type} (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | x :: xs => f x + listSum xs f

def S_sparse_val (i t : Fin 55) : Int :=
  listSum (S_nz i) (fun (col, v) => if col = t then v else 0)

theorem finSum_ite_eq55 (p : Fin 55) (f : Fin 55 → Int) :
    finSum (fun t : Fin 55 => if p = t then f t else 0) = f p := by
  have hgen : ∀ (n : Nat) (q : Fin n) (g : Fin n → Int),
      finSum (fun t : Fin n => if q = t then g t else 0) = g q := by
    intro n
    induction n with
    | zero => intro q; exact Fin.elim0 q
    | succ n ih =>
      intro q g
      simp only [finSum]
      cases q using Fin.cases with
      | zero =>
        have h0eq : (0 : Fin (n + 1)) = ⟨0, Nat.zero_lt_succ n⟩ := rfl
        rw [h0eq]
        simp only [↓reduceIte]
        have htail : finSum (fun i : Fin n => if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then g i.succ else 0) = 0 := by
          have : (fun i : Fin n => if (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = i.succ then g i.succ else 0) =
                 (fun _ : Fin n => (0 : Int)) := by
            funext i
            have hne : (0 : Fin (n + 1)) ≠ i.succ := fun h => by
              have hv : (0 : Nat) = i.val + 1 := congrArg Fin.val h; omega
            simp [hne]
          rw [this, finSum_zero]
        rw [htail]; omega
      | succ q' =>
        have hne0 : q'.succ ≠ ⟨0, Nat.zero_lt_succ n⟩ := fun h => by
          have hv : q'.val + 1 = 0 := congrArg Fin.val h; omega
        simp only [hne0, ↓reduceIte, Int.zero_add]
        have hsucc : (fun i : Fin n => if q'.succ = i.succ then g i.succ else 0) =
                     (fun i : Fin n => if q' = i then g i.succ else 0) := by
          funext i
          by_cases h : q' = i
          · subst h; simp
          · have hns : q'.succ ≠ i.succ := fun hs => h (Fin.succ_inj.mp hs)
            simp [h, hns]
        rw [hsucc, ih q' (fun i => g i.succ)]
  exact hgen 55 p f

theorem finSum_listSum_sparse (l : List (Fin 55 × Int)) (g : Fin 55 → Int) :
    finSum (fun t : Fin 55 => listSum l (fun (col, v) => if col = t then v else 0) * g t) =
    listSum l (fun (col, v) => v * g col) := by
  induction l with
  | nil => simp [listSum, finSum_zero]
  | cons hd tl ih =>
    rcases hd with ⟨col, v⟩
    simp only [listSum]
    have hsplit : finSum (fun t : Fin 55 => ((if col = t then v else 0) + listSum tl (fun (c, w) => if c = t then w else 0)) * g t) =
        finSum (fun t : Fin 55 => (if col = t then v else 0) * g t) +
        finSum (fun t : Fin 55 => listSum tl (fun (c, w) => if c = t then w else 0) * g t) := by
      rw [← finSum_add]; congr 1; funext t; grind
    rw [hsplit, ih]
    have hhead : finSum (fun t : Fin 55 => (if col = t then v else 0) * g t) = v * g col := by
      have : (fun t : Fin 55 => (if col = t then v else 0) * g t) =
             (fun t : Fin 55 => if col = t then v * g t else 0) := by
        funext t; split <;> simp
      rw [this, finSum_ite_eq55]
    rw [hhead]

theorem koszul_eq_sparse :
    ∀ i t : Fin 55, koszulTr0 T_jor3 (pivRow i) (pivCol t) = S_sparse_val i t := by
  decide

theorem sparse_S_mul_Q :
    ∀ i j : Fin 55,
      listSum (S_nz i) (fun (col, v) => v * Q_mat col j) =
      if i = j then 12 else 0 := by
  decide

theorem koszul_witness_SQ (i j : Fin 55) :
    finSum (fun t : Fin 55 => koszulTr0 T_jor3 (pivRow i) (pivCol t) * Q_mat t j) =
    if i = j then 12 else 0 := by
  have heq : (fun t : Fin 55 => koszulTr0 T_jor3 (pivRow i) (pivCol t) * Q_mat t j) =
      (fun t : Fin 55 => S_sparse_val i t * Q_mat t j) := by
    funext t; rw [koszul_eq_sparse i t]
  rw [heq]
  unfold S_sparse_val
  rw [finSum_listSum_sparse, sparse_S_mul_Q i j]

/-- Main Optimality Lower Bound Theorem:
    ANY exact rational/integer bilinear algorithm (symmetric OR asymmetric) for the
    3x3 Symmetric Jordan Product C = AB + BA requires AT LEAST 10 scalar multiplications. -/
theorem jordan3x3_rank_ge_10 {R : Nat} {denom : Int} (hdenom : denom ≠ 0)
    (U V W : Fin R → Fin 6 → Int)
    (hdecomp : ∀ a b c : Fin 6,
      denom * T_jor3 a b c = finSum (fun i : Fin R => U i a * V i b * W i c)) :
    10 ≤ R := by
  rcases koszulTr0_decomp_factor U V W with ⟨c, hc, L, Rm, hLR⟩
  have hT_eq : (fun a b c => denom * T_jor3 a b c) =
      (fun a b c => finSum (fun i : Fin R => U i a * V i b * W i c)) := by
    funext a b c; exact hdecomp a b c
  have hK : ∀ r col : Fin 60,
      (c * denom) * koszulTr0 T_jor3 r col =
      finSum (fun t : Fin (6 * R) => L r t * Rm t col) := by
    intro r col
    have h1 := hLR r col
    rw [← hT_eq, koszulTr0_scale] at h1
    grind
  have hAB : ∀ i j : Fin 55,
      finSum (fun s : Fin (6 * R) =>
        L (pivRow i) s * finSum (fun t : Fin 55 => Rm s (pivCol t) * Q_mat t j)) =
      if i = j then (c * denom) * 12 else 0 := by
    intro i j
    have hswap : finSum (fun s : Fin (6 * R) =>
        L (pivRow i) s * finSum (fun t : Fin 55 => Rm s (pivCol t) * Q_mat t j)) =
        finSum (fun t : Fin 55 =>
          finSum (fun s : Fin (6 * R) => L (pivRow i) s * Rm s (pivCol t)) * Q_mat t j) := by
      have h1 : finSum (fun s : Fin (6 * R) =>
          L (pivRow i) s * finSum (fun t : Fin 55 => Rm s (pivCol t) * Q_mat t j)) =
          finSum (fun s : Fin (6 * R) =>
            finSum (fun t : Fin 55 => (L (pivRow i) s * Rm s (pivCol t)) * Q_mat t j)) := by
        congr 1; funext s; rw [← finSum_mul_left]; congr 1; funext t; grind
      rw [h1, finSum_comm]
      congr 1; funext t; rw [← finSum_mul_right]
    rw [hswap]
    have hsub : finSum (fun t : Fin 55 =>
        finSum (fun s : Fin (6 * R) => L (pivRow i) s * Rm s (pivCol t)) * Q_mat t j) =
        (c * denom) * finSum (fun t : Fin 55 => koszulTr0 T_jor3 (pivRow i) (pivCol t) * Q_mat t j) := by
      rw [← finSum_mul_left]
      congr 1; funext t
      rw [← hK (pivRow i) (pivCol t)]; grind
    rw [hsub, koszul_witness_SQ i j]
    split <;> grind
  have hne : (c * denom) * 12 ≠ 0 := Int.mul_ne_zero (Int.mul_ne_zero hc hdenom) (by decide)
  have h55 : 55 ≤ 6 * R := matrix_factor_dim_le hne
    (fun i s => L (pivRow i) s)
    (fun s j => finSum (fun t : Fin 55 => Rm s (pivCol t) * Q_mat t j))
    hAB
  omega

/-- Corollary: A 9-multiplication exact algorithm for 3x3 Symmetric Jordan Product is IMPOSSIBLE. -/
theorem jordan3x3_rank9_impossible :
    ¬ ∃ (denom : Int), denom ≠ 0 ∧
      ∃ (U V W : Fin 9 → Fin 6 → Int),
        ∀ a b c : Fin 6,
          denom * T_jor3 a b c = finSum (fun i : Fin 9 => U i a * V i b * W i c) := by
  rintro ⟨denom, hdenom, U, V, W, hdecomp⟩
  have h10 : 10 ≤ 9 := jordan3x3_rank_ge_10 hdenom U V W hdecomp
  omega

end AntaresJordan3x3LowerBound
