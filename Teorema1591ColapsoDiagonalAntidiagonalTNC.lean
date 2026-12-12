/-
  Teorema #1591 del Índice Maestro de MILO — Extracto puro
  Identificador: MILO_Seccion_8_172.colapso_diagonal_y_antidiagonal_TNC_8_172
  Fuente interna: FORMAL_N3/TNC40_Unicidad2Adica_y_Mod64_8_172.lean (líneas 29–69 y 221–240)
  Dominio: Cuadrados mágicos 3×3 de cuadrados perfectos estrictamente positivos (+z² > 0),
           Nivel 3 (N3), rama c = 1, bloque 40 TNC, Sección 8.172.
-/
import Mathlib.Data.Int.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace MILO_Seccion_8_172

private lemma dvd_pow2_of_dvd_mul_odd (N : ℕ) {c x : ℤ}
    (hc : c % 2 = 1) (h : ((2 : ℤ) ^ N) ∣ c * x) : ((2 : ℤ) ^ N) ∣ x := by
  induction N generalizing x with
  | zero => exact one_dvd x
  | succ n ih =>
    have h2 : (2 : ℤ) ∣ c * x := by
      rcases h with ⟨q, hq⟩
      exact ⟨(2 : ℤ) ^ n * q, by rw [hq]; ring⟩
    have hx_even : x % 2 = 0 := by
      by_contra hodd
      have hx1 : x % 2 = 1 := by omega
      set qc := c / 2
      set qx := x / 2
      have hc' : c = 2 * qc + 1 := by omega
      have hx' : x = 2 * qx + 1 := by omega
      have : c * x = 2 * (2 * qc * qx + qc + qx) + 1 := by rw [hc', hx']; ring
      omega
    set qx := x / 2
    have hx' : x = 2 * qx := by omega
    have hsub : ((2 : ℤ) ^ n) ∣ c * qx := by
      rcases h with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      have hmul : 2 * (c * qx) = 2 * ((2 : ℤ) ^ n * q) := by
        calc 2 * (c * qx) = c * (2 * qx) := by ring
          _ = c * x := by rw [← hx']
          _ = (2 : ℤ) ^ (n + 1) * q := hq
          _ = 2 * ((2 : ℤ) ^ n * q) := by ring
      linarith
    rcases ih hsub with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [hx', ht]
    ring

private lemma cancel_odd_zmod_pow2 (N : ℕ) {c x : ℤ}
    (hc : c % 2 = 1) (h : ((c : ZMod (2 ^ N)) * (x : ZMod (2 ^ N))) = 0) :
    (x : ZMod (2 ^ N)) = 0 := by
  have hcast : ((c * x : ℤ) : ZMod (2 ^ N)) = 0 := by simpa [Int.cast_mul] using h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hcast ⊢
  have hcast' : ((2 : ℤ) ^ N) ∣ c * x := by simpa using hcast
  have hres := dvd_pow2_of_dvd_mul_odd N hc hcast'
  simpa using hres

/-- **Teorema #1591 (Sección 8.172) — Colapso diagonal (`k ≡ j`) y antidiagonal (`k + j ≡ 0`)
en el régimen `s_q = 1, w_q = 1, s_r = 1`:**
En cualquier precisión `2^N` y para cualquier unidad impar `u_r`, cuando `s_q = 1, w_q = 1, s_r = 1`,
la ecuación del segundo eje fuerza `(k : ZMod (2^N)) = (j : ZMod (2^N))` si `ε_r = +1`, y
`(k : ZMod (2^N)) + (j : ZMod (2^N)) = 0` si `ε_r = -1`. -/
theorem colapso_diagonal_y_antidiagonal_TNC_8_172
    (N : ℕ) (ur k j er : ℤ) (A : ZMod (2 ^ N))
    (hur : ur % 2 = 1) (her : er = 1 ∨ er = -1)
    (haxis2 : A + (ur : ZMod (2 ^ N)) * k = A + (er : ZMod (2 ^ N)) * (ur : ZMod (2 ^ N)) * j) :
    (er = 1 → (k : ZMod (2 ^ N)) = (j : ZMod (2 ^ N))) ∧
    (er = -1 → (k : ZMod (2 ^ N)) + (j : ZMod (2 ^ N)) = 0) := by
  constructor
  · intro h1
    subst h1
    have hdiff : ((ur : ZMod (2 ^ N)) * ((k - j : ℤ) : ZMod (2 ^ N))) = 0 := by
      push_cast; linear_combination haxis2
    have h0 := cancel_odd_zmod_pow2 N hur hdiff
    push_cast at h0
    exact sub_eq_zero.mp h0
  · intro h1
    subst h1
    have hsum : ((ur : ZMod (2 ^ N)) * ((k + j : ℤ) : ZMod (2 ^ N))) = 0 := by
      push_cast; linear_combination haxis2
    have h0 := cancel_odd_zmod_pow2 N hur hsum
    simpa [Int.cast_add] using h0

#print axioms colapso_diagonal_y_antidiagonal_TNC_8_172

end MILO_Seccion_8_172
