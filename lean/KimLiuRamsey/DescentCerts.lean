import KimLiuRamsey.KappaWitness

/-!
# KimLiuRamsey.DescentCerts

Kernel-verified (`by decide`, zero `native_decide`, zero `sorry`, zero custom axioms)
rational witness certificates (`KappaCert`) for:
1. Sharpened multicolor bounds (`opt_r3_s1_cert`..`opt_r3_s3_cert` for $R_3(k) \le 24.13^k$ and
   `opt_r4_s1_cert`..`opt_r4_s4_cert` for $R_4(k) \le 248.50^k$).
2. Section 8 retained-set weighted blue descent (`sec8_pair1_cert`, 6 symmetric-cone certificates
   `sec8_sym_c*`, `sec8_desc_high_cert`, 14 dense-stage certificates `sec8_dense_cert_*`,
   10 end-of-descent certificates `sec8_end_cert_*`, and `sec8_diag_3499_cert` for $R(k, k) \le 3.499^k$).
-/

namespace KimLiuRamsey

set_option exponentiation.threshold 16384

def opt_r3_s1_cert : KappaCert where
  p := ((594087 : Rat) / (1000000 : Rat))
  mu := ((6199 : Rat) / (20000 : Rat))
  lam := ((101657 : Rat) / (500000 : Rat))
  wn := 5
  wd := 2
  km := 1600000
  m0 := 2048
  p0 := 43
  eta0 := ((687 : Rat) / (1000 : Rat))
  s1 := ((2048687 : Rat) / (2048000 : Rat))
  s2 := ((12493863 : Rat) / (12500000 : Rat))
  s1_m1_lo := ((19868478859 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((795005749 : Rat) / (400000000 : Rat))
  s2_m1_lo := ((3659560967 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((365776427 : Rat) / (1000000000 : Rat))
  N0_hi := ((1661537069 : Rat) / (1250000000 : Rat))
  C_c := ((1661133293 : Rat) / (1250000000 : Rat))
  C_s := ((2350953 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((678914140302412887174517047448529214911164313949220721372847672449518438696682128524076121331754324888329996244433442957802450343323169681152631582349518423235025088082619207785512035470712456973206141925138005517239159230684564890271557391044985387385716332791 : Rat) / (50000000 : Rat))
  n_pow_hi := ((1021514963799977789890683979558401615970247489916660689708207205044520809492788544767455124193796990011832562333146640184572286278377942981190153491039711348826709971885226628327928844447726036587922802559466097125023846439590783844135982612249968123322938606351 : Rat) / (100000000 : Rat))
  phi0_lo := ((2658459627 : Rat) / (2000000000 : Rat))
  r0 := ((112057267 : Rat) / (100000000 : Rat))
  c1 := ((47726299 : Rat) / (50000000 : Rat))
  k0 := ((180940391 : Rat) / (100000000 : Rat))
  val_u := ((1249838713 : Rat) / (1250000000 : Rat))
  one_plus_u := ((138149223 : Rat) / (100000000 : Rat))
  rho_mid := ((38388323 : Rat) / (50000000 : Rat))
  r_lam := ((52877012980757 : Rat) / (100000000000000 : Rat))
  p_star_short := ((59408687 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 687 1000 (by decide) (by decide), rat_div_pos_of_nat 2048687 2048000 (by decide) (by decide), rat_div_pos_of_nat 12493863 12500000 (by decide) (by decide), rat_div_pos_of_nat 19868478859 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3659560967 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1661537069 1250000000 (by decide) (by decide), rat_div_pos_of_nat 1661133293 1250000000 (by decide) (by decide), rat_div_pos_of_nat 2350953 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2658459627 2000000000 (by decide) (by decide), rat_div_pos_of_nat 112057267 100000000 (by decide) (by decide), rat_div_pos_of_nat 47726299 50000000 (by decide) (by decide), rat_div_pos_of_nat 180940391 100000000 (by decide) (by decide), rat_div_pos_of_nat 1249838713 1250000000 (by decide) (by decide), rat_div_pos_of_nat 138149223 100000000 (by decide) (by decide), rat_div_pos_of_nat 38388323 50000000 (by decide) (by decide), rat_div_pos_of_nat 59408687 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 19868478859 10000000000 2048687 2048000 2047 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 2048687 2048000 2048 795005749 400000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3659560967 10000000000 12493863 12500000 2047 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 12493863 12500000 2048 365776427 1000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1661133293 : Rat) / (1250000000 : Rat)) + ((2350953 : Rat) / (5000000000 : Rat)) * ((687 : Rat) / (1000 : Rat)) = (6646148276711 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 678914140302412887174517047448529214911164313949220721372847672449518438696682128524076121331754324888329996244433442957802450343323169681152631582349518423235025088082619207785512035470712456973206141925138005517239159230684564890271557391044985387385716332791 50000000 6646148276711 5000000000000 2048 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 1661537069 1250000000 2047 1021514963799977789890683979558401615970247489916660689708207205044520809492788544767455124193796990011832562333146640184572286278377942981190153491039711348826709971885226628327928844447726036587922802559466097125023846439590783844135982612249968123322938606351 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 112057267 100000000 5 2658459627 2000000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 38388323 50000000 1249838713 1250000000 2048 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 101657 500000 2 52877012980757 100000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((594087 : Rat) / (1000000 : Rat)) - 1 / (((1600000 * 5 : Nat) : Rat))) = (649461 : Rat) / (1600000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 649461 1600000 43 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((52877012980757 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((138149223 : Rat) / (100000000 : Rat)) = (73049182578525073167333 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((59408687 : Rat) / (100000000 : Rat)) * ((38388323 : Rat) / (50000000 : Rat)) = (2280599865561901 : Rat) / (5000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 73049182578525073167333 100000000000000000000000 5 2280599865561901 5000000000000000 2 (by decide) (by decide) (by decide))

def opt_r3_s2_cert : KappaCert where
  p := ((205339 : Rat) / (500000 : Rat))
  mu := ((102023 : Rat) / (200000 : Rat))
  lam := ((100269 : Rat) / (500000 : Rat))
  wn := 4
  wd := 7
  km := 2000000
  m0 := 2048
  p0 := 70
  eta0 := ((537 : Rat) / (1000 : Rat))
  s1 := ((2048537 : Rat) / (2048000 : Rat))
  s2 := ((99981727 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((4275744199 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((8553730659 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((1375840327 : Rat) / (2000000000 : Rat))
  s2_m_hi := ((34389723 : Rat) / (50000000 : Rat))
  N0_hi := ((11078980789 : Rat) / (10000000000 : Rat))
  C_c := ((2769469973 : Rat) / (2500000000 : Rat))
  C_s := ((410027 : Rat) / (2000000000 : Rat))
  z_pow_lo := ((683252930787716370223878424967095457401570321660657758257384205718109705514702534690910628980199883 : Rat) / (50000000 : Rat))
  n_pow_hi := ((77088511539084769587191067591760550413623755957496024458477983558039580464123074718507538170608621 : Rat) / (6250000 : Rat))
  phi0_lo := ((5539515947 : Rat) / (5000000000 : Rat))
  r0 := ((59820243 : Rat) / (50000000 : Rat))
  c1 := ((32144693 : Rat) / (50000000 : Rat))
  k0 := ((16396281 : Rat) / (50000000 : Rat))
  val_u := ((1249756163 : Rat) / (1250000000 : Rat))
  one_plus_u := ((10888847 : Rat) / (6250000 : Rat))
  rho_mid := ((13412549 : Rat) / (20000000 : Rat))
  r_lam := ((6009580939869 : Rat) / (100000000000000 : Rat))
  p_star_short := ((41067787 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 537 1000 (by decide) (by decide), rat_div_pos_of_nat 2048537 2048000 (by decide) (by decide), rat_div_pos_of_nat 99981727 100000000 (by decide) (by decide), rat_div_pos_of_nat 4275744199 2500000000 (by decide) (by decide), rat_div_pos_of_nat 1375840327 2000000000 (by decide) (by decide), rat_div_pos_of_nat 11078980789 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2769469973 2500000000 (by decide) (by decide), rat_div_pos_of_nat 410027 2000000000 (by decide) (by decide), rat_div_pos_of_nat 5539515947 5000000000 (by decide) (by decide), rat_div_pos_of_nat 59820243 50000000 (by decide) (by decide), rat_div_pos_of_nat 32144693 50000000 (by decide) (by decide), rat_div_pos_of_nat 16396281 50000000 (by decide) (by decide), rat_div_pos_of_nat 1249756163 1250000000 (by decide) (by decide), rat_div_pos_of_nat 10888847 6250000 (by decide) (by decide), rat_div_pos_of_nat 13412549 20000000 (by decide) (by decide), rat_div_pos_of_nat 41067787 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 4275744199 2500000000 2048537 2048000 2047 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 2048537 2048000 2048 8553730659 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 1375840327 2000000000 99981727 100000000 2047 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99981727 100000000 2048 34389723 50000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2769469973 : Rat) / (2500000000 : Rat)) + ((410027 : Rat) / (2000000000 : Rat)) * ((537 : Rat) / (1000 : Rat)) = (2215796162899 : Rat) / (2000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 683252930787716370223878424967095457401570321660657758257384205718109705514702534690910628980199883 50000000 2215796162899 2000000000000 2048 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11078980789 10000000000 2047 77088511539084769587191067591760550413623755957496024458477983558039580464123074718507538170608621 6250000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 59820243 50000000 4 5539515947 5000000000 7 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 13412549 20000000 1249756163 1250000000 2048 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 100269 500000 7 6009580939869 100000000000000 4 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((205339 : Rat) / (500000 : Rat)) - 1 / (((2000000 * 4 : Nat) : Rat))) = (4714577 : Rat) / (8000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 4714577 8000000 70 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((6009580939869 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((10888847 : Rat) / (6250000 : Rat)) = (654374073883508299277 : Rat) / (6250000000000000000000 : Rat) := by grind only
    have heqR : ((41067787 : Rat) / (100000000 : Rat)) * ((13412549 : Rat) / (20000000 : Rat)) = (550823705459063 : Rat) / (2000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 654374073883508299277 6250000000000000000000 4 550823705459063 2000000000000000 7 (by decide) (by decide) (by decide))

def opt_r3_s3_cert : KappaCert where
  p := ((1 : Rat) / (3 : Rat))
  mu := ((72521 : Rat) / (125000 : Rat))
  lam := ((178643 : Rat) / (1000000 : Rat))
  wn := 3
  wd := 10
  km := 2666667
  m0 := 2048
  p0 := 90
  eta0 := ((93 : Rat) / (200 : Rat))
  s1 := ((409693 : Rat) / (409600 : Rat))
  s2 := ((99988647 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((3183137591 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((127354413 : Rat) / (80000000 : Rat))
  s2_m1_lo := ((792621793 : Rat) / (1000000000 : Rat))
  s2_m_hi := ((1981329517 : Rat) / (2500000000 : Rat))
  N0_hi := ((2117995651 : Rat) / (2000000000 : Rat))
  C_c := ((5294686803 : Rat) / (5000000000 : Rat))
  C_s := ((81273 : Rat) / (625000000 : Rat))
  z_pow_lo := ((30196169478717371556387790342755516308173258545388082601 : Rat) / (31250 : Rat))
  n_pow_hi := ((11405515508666039986994996610921130294251997412951378485013 : Rat) / (12500000 : Rat))
  phi0_lo := ((10590022497 : Rat) / (10000000000 : Rat))
  r0 := ((30264229 : Rat) / (25000000 : Rat))
  c1 := ((14293029 : Rat) / (25000000 : Rat))
  k0 := ((3124459 : Rat) / (20000000 : Rat))
  val_u := ((9997910123 : Rat) / (10000000000 : Rat))
  one_plus_u := ((191993113 : Rat) / (100000000 : Rat))
  rho_mid := ((32588891 : Rat) / (50000000 : Rat))
  r_lam := ((321084995479 : Rat) / (100000000000000 : Rat))
  p_star_short := ((833333 : Rat) / (2500000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 93 200 (by decide) (by decide), rat_div_pos_of_nat 409693 409600 (by decide) (by decide), rat_div_pos_of_nat 99988647 100000000 (by decide) (by decide), rat_div_pos_of_nat 3183137591 2000000000 (by decide) (by decide), rat_div_pos_of_nat 792621793 1000000000 (by decide) (by decide), rat_div_pos_of_nat 2117995651 2000000000 (by decide) (by decide), rat_div_pos_of_nat 5294686803 5000000000 (by decide) (by decide), rat_div_pos_of_nat 81273 625000000 (by decide) (by decide), rat_div_pos_of_nat 10590022497 10000000000 (by decide) (by decide), rat_div_pos_of_nat 30264229 25000000 (by decide) (by decide), rat_div_pos_of_nat 14293029 25000000 (by decide) (by decide), rat_div_pos_of_nat 3124459 20000000 (by decide) (by decide), rat_div_pos_of_nat 9997910123 10000000000 (by decide) (by decide), rat_div_pos_of_nat 191993113 100000000 (by decide) (by decide), rat_div_pos_of_nat 32588891 50000000 (by decide) (by decide), rat_div_pos_of_nat 833333 2500000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3183137591 2000000000 409693 409600 2047 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 409693 409600 2048 127354413 80000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 792621793 1000000000 99988647 100000000 2047 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99988647 100000000 2048 1981329517 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5294686803 : Rat) / (5000000000 : Rat)) + ((81273 : Rat) / (625000000 : Rat)) * ((93 : Rat) / (200 : Rat)) = (8273420529 : Rat) / (7812500000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 30196169478717371556387790342755516308173258545388082601 31250 8273420529 7812500000 2048 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2117995651 2000000000 2047 11405515508666039986994996610921130294251997412951378485013 12500000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 30264229 25000000 3 10590022497 10000000000 10 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 32588891 50000000 9997910123 10000000000 2048 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 178643 1000000 10 321084995479 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (3 : Rat)) - 1 / (((2666667 * 3 : Nat) : Rat))) = (5333335 : Rat) / (8000001 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 5333335 8000001 90 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((321084995479 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((191993113 : Rat) / (100000000 : Rat)) = (616461078196233354383 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((833333 : Rat) / (2500000 : Rat)) * ((32588891 : Rat) / (50000000 : Rat)) = (27157398303703 : Rat) / (125000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 616461078196233354383 100000000000000000000000 3 27157398303703 125000000000000 10 (by decide) (by decide) (by decide))

def opt_r4_s1_cert : KappaCert where
  p := ((472037 : Rat) / (1000000 : Rat))
  mu := ((205493 : Rat) / (500000 : Rat))
  lam := ((121417 : Rat) / (1000000 : Rat))
  wn := 61
  wd := 30
  km := 2098361
  m0 := 4096
  p0 := 59
  eta0 := ((791 : Rat) / (1000 : Rat))
  s1 := ((4096791 : Rat) / (4096000 : Rat))
  s2 := ((49991367 : Rat) / (50000000 : Rat))
  s1_m1_lo := ((22050066751 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((5513581239 : Rat) / (2500000000 : Rat))
  s2_m1_lo := ((4930701879 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((985970109 : Rat) / (2000000000 : Rat))
  N0_hi := ((13013235939 : Rat) / (10000000000 : Rat))
  C_c := ((13011675381 : Rat) / (10000000000 : Rat))
  C_s := ((1972893 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((332816537070812322045019152323428578782484559247486226095148431096832719673733770000522880581204456066169157855502149658972613190664487511952344865404474306245810793758202440673035251726661862517970757902776624158452820105099654075072990776375718829703735380199898261161744989602514928729885884449900400288063693258916101225287357694844728029802152426089138746571903193078145705846549554862690921721802761192065775939214459532184044244280379945499609159184408709953706164770333 : Rat) / (100000000 : Rat))
  n_pow_hi := ((63938074396794915034745021124236018547137249227004688545761603189601478029130395168273151075284663136991385214970407263818843327237948610315134029902227554193582155887895261335657990632115134446163041481866011036741457413470401460265511565321609507907919446503105427175287622078779180436076101250549424252625108431513836514322221192105478877418434604316659031804698294567330751574406125440539093607035307567687271688431916101153009866472756572034731099143942221930775531056439 : Rat) / (25000000 : Rat))
  phi0_lo := ((3253309031 : Rat) / (2500000000 : Rat))
  r0 := ((113829563 : Rat) / (100000000 : Rat))
  c1 := ((59111553 : Rat) / (50000000 : Rat))
  k0 := ((130115893 : Rat) / (100000000 : Rat))
  val_u := ((9998900683 : Rat) / (10000000000 : Rat))
  one_plus_u := ((31250753 : Rat) / (20000000 : Rat))
  rho_mid := ((6374337 : Rat) / (10000000 : Rat))
  r_lam := ((7090480229781 : Rat) / (20000000000000 : Rat))
  p_star_short := ((47203699 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 791 1000 (by decide) (by decide), rat_div_pos_of_nat 4096791 4096000 (by decide) (by decide), rat_div_pos_of_nat 49991367 50000000 (by decide) (by decide), rat_div_pos_of_nat 22050066751 10000000000 (by decide) (by decide), rat_div_pos_of_nat 4930701879 10000000000 (by decide) (by decide), rat_div_pos_of_nat 13013235939 10000000000 (by decide) (by decide), rat_div_pos_of_nat 13011675381 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1972893 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3253309031 2500000000 (by decide) (by decide), rat_div_pos_of_nat 113829563 100000000 (by decide) (by decide), rat_div_pos_of_nat 59111553 50000000 (by decide) (by decide), rat_div_pos_of_nat 130115893 100000000 (by decide) (by decide), rat_div_pos_of_nat 9998900683 10000000000 (by decide) (by decide), rat_div_pos_of_nat 31250753 20000000 (by decide) (by decide), rat_div_pos_of_nat 6374337 10000000 (by decide) (by decide), rat_div_pos_of_nat 47203699 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 22050066751 10000000000 4096791 4096000 4095 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 4096791 4096000 4096 5513581239 2500000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 4930701879 10000000000 49991367 50000000 4095 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 49991367 50000000 4096 985970109 2000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((13011675381 : Rat) / (10000000000 : Rat)) + ((1972893 : Rat) / (10000000000 : Rat)) * ((791 : Rat) / (1000 : Rat)) = (13013235939363 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 332816537070812322045019152323428578782484559247486226095148431096832719673733770000522880581204456066169157855502149658972613190664487511952344865404474306245810793758202440673035251726661862517970757902776624158452820105099654075072990776375718829703735380199898261161744989602514928729885884449900400288063693258916101225287357694844728029802152426089138746571903193078145705846549554862690921721802761192065775939214459532184044244280379945499609159184408709953706164770333 100000000 13013235939363 10000000000000 4096 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 13013235939 10000000000 4095 63938074396794915034745021124236018547137249227004688545761603189601478029130395168273151075284663136991385214970407263818843327237948610315134029902227554193582155887895261335657990632115134446163041481866011036741457413470401460265511565321609507907919446503105427175287622078779180436076101250549424252625108431513836514322221192105478877418434604316659031804698294567330751574406125440539093607035307567687271688431916101153009866472756572034731099143942221930775531056439 25000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 113829563 100000000 61 3253309031 2500000000 30 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 6374337 10000000 9998900683 10000000000 4096 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 121417 1000000 30 7090480229781 20000000000000 61 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((472037 : Rat) / (1000000 : Rat)) - 1 / (((2098361 * 61 : Nat) : Rat))) = (67579276087223 : Rat) / (128000021000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 67579276087223 128000021000000 59 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((7090480229781 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((31250753 : Rat) / (20000000 : Rat)) = (11079142315613495005403 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((47203699 : Rat) / (100000000 : Rat)) * ((6374337 : Rat) / (10000000 : Rat)) = (300892285072563 : Rat) / (1000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 11079142315613495005403 20000000000000000000000 61 300892285072563 1000000000000000 30 (by decide) (by decide) (by decide))

def opt_r4_s2_cert : KappaCert where
  p := ((167083 : Rat) / (500000 : Rat))
  mu := ((142063 : Rat) / (250000 : Rat))
  lam := ((10359 : Rat) / (62500 : Rat))
  wn := 11
  wd := 29
  km := 11636364
  m0 := 4096
  p0 := 89
  eta0 := ((103 : Rat) / (200 : Rat))
  s1 := ((819303 : Rat) / (819200 : Rat))
  s2 := ((99993689 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((16733739239 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((8367921607 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((7722525807 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((193050961 : Rat) / (250000000 : Rat))
  N0_hi := ((670884091 : Rat) / (625000000 : Rat))
  C_c := ((2683441721 : Rat) / (2500000000 : Rat))
  C_s := ((367583 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((13197697255181569705432803809860765124645748509480331061082646274033301017231467986332683996018883986736398430425221431709000494340239 : Rat) / (12500000 : Rat))
  n_pow_hi := ((12294880363667867025624317810287176438495143989106661170802111042979558852983450866322489532027636367074655728955807179000082408881803 : Rat) / (12500000 : Rat))
  phi0_lo := ((5367151019 : Rat) / (5000000000 : Rat))
  r0 := ((3766873 : Rat) / (3125000 : Rat))
  c1 := ((63742167 : Rat) / (100000000 : Rat))
  k0 := ((19970321 : Rat) / (100000000 : Rat))
  val_u := ((1999776437 : Rat) / (2000000000 : Rat))
  one_plus_u := ((189915799 : Rat) / (100000000 : Rat))
  rho_mid := ((63262173 : Rat) / (100000000 : Rat))
  r_lam := ((437647292237 : Rat) / (50000000000000 : Rat))
  p_star_short := ((33416599 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 103 200 (by decide) (by decide), rat_div_pos_of_nat 819303 819200 (by decide) (by decide), rat_div_pos_of_nat 99993689 100000000 (by decide) (by decide), rat_div_pos_of_nat 16733739239 10000000000 (by decide) (by decide), rat_div_pos_of_nat 7722525807 10000000000 (by decide) (by decide), rat_div_pos_of_nat 670884091 625000000 (by decide) (by decide), rat_div_pos_of_nat 2683441721 2500000000 (by decide) (by decide), rat_div_pos_of_nat 367583 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5367151019 5000000000 (by decide) (by decide), rat_div_pos_of_nat 3766873 3125000 (by decide) (by decide), rat_div_pos_of_nat 63742167 100000000 (by decide) (by decide), rat_div_pos_of_nat 19970321 100000000 (by decide) (by decide), rat_div_pos_of_nat 1999776437 2000000000 (by decide) (by decide), rat_div_pos_of_nat 189915799 100000000 (by decide) (by decide), rat_div_pos_of_nat 63262173 100000000 (by decide) (by decide), rat_div_pos_of_nat 33416599 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 16733739239 10000000000 819303 819200 4095 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 819303 819200 4096 8367921607 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 7722525807 10000000000 99993689 100000000 4095 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99993689 100000000 4096 193050961 250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2683441721 : Rat) / (2500000000 : Rat)) + ((367583 : Rat) / (5000000000 : Rat)) * ((103 : Rat) / (200 : Rat)) = (1073414549449 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 13197697255181569705432803809860765124645748509480331061082646274033301017231467986332683996018883986736398430425221431709000494340239 12500000 1073414549449 1000000000000 4096 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 670884091 625000000 4095 12294880363667867025624317810287176438495143989106661170802111042979558852983450866322489532027636367074655728955807179000082408881803 12500000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 3766873 3125000 11 5367151019 5000000000 29 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 63262173 100000000 1999776437 2000000000 4096 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 10359 62500 29 437647292237 50000000000000 11 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((167083 : Rat) / (500000 : Rat)) - 1 / (((11636364 * 11 : Nat) : Rat))) = (10653344457917 : Rat) / (16000000500000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 10653344457917 16000000500000 89 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((437647292237 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((189915799 : Rat) / (100000000 : Rat)) = (1662322703707716963059 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((33416599 : Rat) / (100000000 : Rat)) * ((63262173 : Rat) / (100000000 : Rat)) = (2114006667009627 : Rat) / (10000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 1662322703707716963059 100000000000000000000000 11 2114006667009627 10000000000000000 29 (by decide) (by decide) (by decide))

def opt_r4_s3_cert : KappaCert where
  p := ((17443 : Rat) / (62500 : Rat))
  mu := ((154251 : Rat) / (250000 : Rat))
  lam := ((163827 : Rat) / (1000000 : Rat))
  wn := 8
  wd := 47
  km := 16000000
  m0 := 4096
  p0 := 110
  eta0 := ((403 : Rat) / (1000 : Rat))
  s1 := ((4096403 : Rat) / (4096000 : Rat))
  s2 := ((99996191 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((3740325067 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((3740693073 : Rat) / (2500000000 : Rat))
  s2_m1_lo := ((4277875003 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((8555424119 : Rat) / (10000000000 : Rat))
  N0_hi := ((1292954757 : Rat) / (1250000000 : Rat))
  C_c := ((10343462167 : Rat) / (10000000000 : Rat))
  C_s := ((436453 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((126444475857266167976556931346966779727149834525566217801700263782367 : Rat) / (100000000 : Rat))
  n_pow_hi := ((61121820539347897638079185944477920419882847424621881208448533233381 : Rat) / (50000000 : Rat))
  phi0_lo := ((10343643407 : Rat) / (10000000000 : Rat))
  r0 := ((3811159 : Rat) / (3125000 : Rat))
  c1 := ((49825189 : Rat) / (100000000 : Rat))
  k0 := ((8359341 : Rat) / (100000000 : Rat))
  val_u := ((1999798999 : Rat) / (2000000000 : Rat))
  one_plus_u := ((325759 : Rat) / (160000 : Rat))
  rho_mid := ((66254239 : Rat) / (100000000 : Rat))
  r_lam := ((605974983 : Rat) / (25000000000000 : Rat))
  p_star_short := ((27908799 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 403 1000 (by decide) (by decide), rat_div_pos_of_nat 4096403 4096000 (by decide) (by decide), rat_div_pos_of_nat 99996191 100000000 (by decide) (by decide), rat_div_pos_of_nat 3740325067 2500000000 (by decide) (by decide), rat_div_pos_of_nat 4277875003 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1292954757 1250000000 (by decide) (by decide), rat_div_pos_of_nat 10343462167 10000000000 (by decide) (by decide), rat_div_pos_of_nat 436453 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10343643407 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3811159 3125000 (by decide) (by decide), rat_div_pos_of_nat 49825189 100000000 (by decide) (by decide), rat_div_pos_of_nat 8359341 100000000 (by decide) (by decide), rat_div_pos_of_nat 1999798999 2000000000 (by decide) (by decide), rat_div_pos_of_nat 325759 160000 (by decide) (by decide), rat_div_pos_of_nat 66254239 100000000 (by decide) (by decide), rat_div_pos_of_nat 27908799 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3740325067 2500000000 4096403 4096000 4095 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 4096403 4096000 4096 3740693073 2500000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 4277875003 5000000000 99996191 100000000 4095 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99996191 100000000 4096 8555424119 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10343462167 : Rat) / (10000000000 : Rat)) + ((436453 : Rat) / (10000000000 : Rat)) * ((403 : Rat) / (1000 : Rat)) = (10343638057559 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 126444475857266167976556931346966779727149834525566217801700263782367 100000000 10343638057559 10000000000000 4096 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 1292954757 1250000000 4095 61121820539347897638079185944477920419882847424621881208448533233381 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 3811159 3125000 8 10343643407 10000000000 47 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 66254239 100000000 1999798999 2000000000 4096 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 163827 1000000 47 605974983 25000000000000 8 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((17443 : Rat) / (62500 : Rat)) - 1 / (((16000000 * 8 : Nat) : Rat))) = (92276737 : Rat) / (128000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 92276737 128000000 110 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((605974983 : Rat) / (25000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((325759 : Rat) / (160000 : Rat)) = (7896072179809639 : Rat) / (160000000000000000000 : Rat) := by grind only
    have heqR : ((27908799 : Rat) / (100000000 : Rat)) * ((66254239 : Rat) / (100000000 : Rat)) = (1849076239148961 : Rat) / (10000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 7896072179809639 160000000000000000000 8 1849076239148961 10000000000000000 47 (by decide) (by decide) (by decide))

def opt_r4_s4_cert : KappaCert where
  p := ((1 : Rat) / (4 : Rat))
  mu := ((315039 : Rat) / (500000 : Rat))
  lam := ((10171 : Rat) / (62500 : Rat))
  wn := 1
  wd := 10
  km := 128000000
  m0 := 4096
  p0 := 125
  eta0 := ((17 : Rat) / (50 : Rat))
  s1 := ((204817 : Rat) / (204800 : Rat))
  s2 := ((99997233 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((7024055779 : Rat) / (5000000000 : Rat))
  s1_m_hi := ((7024638831 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((8928736319 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((4464244631 : Rat) / (5000000000 : Rat))
  N0_hi := ((5104343161 : Rat) / (5000000000 : Rat))
  C_c := ((1276072511 : Rat) / (1250000000 : Rat))
  C_s := ((312461 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((550231628368121287367914624543982243179182007 : Rat) / (100000000 : Rat))
  n_pow_hi := ((269491590842126830820611137125517676396969887 : Rat) / (50000000 : Rat))
  phi0_lo := ((2552174131 : Rat) / (2500000000 : Rat))
  r0 := ((122942753 : Rat) / (100000000 : Rat))
  c1 := ((40879491 : Rat) / (100000000 : Rat))
  k0 := ((2442913 : Rat) / (50000000 : Rat))
  val_u := ((9999126801 : Rat) / (10000000000 : Rat))
  one_plus_u := ((204655811 : Rat) / (100000000 : Rat))
  rho_mid := ((34964913 : Rat) / (50000000 : Rat))
  r_lam := ((325669 : Rat) / (25000000000000 : Rat))
  p_star_short := ((24999999 : Rat) / (100000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 17 50 (by decide) (by decide), rat_div_pos_of_nat 204817 204800 (by decide) (by decide), rat_div_pos_of_nat 99997233 100000000 (by decide) (by decide), rat_div_pos_of_nat 7024055779 5000000000 (by decide) (by decide), rat_div_pos_of_nat 8928736319 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5104343161 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1276072511 1250000000 (by decide) (by decide), rat_div_pos_of_nat 312461 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2552174131 2500000000 (by decide) (by decide), rat_div_pos_of_nat 122942753 100000000 (by decide) (by decide), rat_div_pos_of_nat 40879491 100000000 (by decide) (by decide), rat_div_pos_of_nat 2442913 50000000 (by decide) (by decide), rat_div_pos_of_nat 9999126801 10000000000 (by decide) (by decide), rat_div_pos_of_nat 204655811 100000000 (by decide) (by decide), rat_div_pos_of_nat 34964913 50000000 (by decide) (by decide), rat_div_pos_of_nat 24999999 100000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 7024055779 5000000000 204817 204800 4095 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204817 204800 4096 7024638831 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 8928736319 10000000000 99997233 100000000 4095 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99997233 100000000 4096 4464244631 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1276072511 : Rat) / (1250000000 : Rat)) + ((312461 : Rat) / (10000000000 : Rat)) * ((17 : Rat) / (50 : Rat)) = (510434316237 : Rat) / (500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 550231628368121287367914624543982243179182007 100000000 510434316237 500000000000 4096 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5104343161 5000000000 4095 269491590842126830820611137125517676396969887 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 122942753 100000000 1 2552174131 2500000000 10 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 34964913 50000000 9999126801 10000000000 4096 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 10171 62500 10 325669 25000000000000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (4 : Rat)) - 1 / (((128000000 * 1 : Nat) : Rat))) = (96000001 : Rat) / (128000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 96000001 128000000 125 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((325669 : Rat) / (25000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((204655811 : Rat) / (100000000 : Rat)) = (2666002337158171 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((24999999 : Rat) / (100000000 : Rat)) * ((34964913 : Rat) / (50000000 : Rat)) = (874122790035087 : Rat) / (5000000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 2666002337158171 100000000000000000000000 1 874122790035087 5000000000000000 10 (by decide) (by decide) (by decide))

def sec8_pair1_cert : KappaCert where
  p := ((1461 : Rat) / (2000 : Rat))
  mu := ((1 : Rat) / (5 : Rat))
  lam := ((457 : Rat) / (1250 : Rat))
  wn := 57
  wd := 20
  km := 17544
  m0 := 1024
  p0 := 31
  eta0 := ((527 : Rat) / (1000 : Rat))
  s1 := ((1024527 : Rat) / (1024000 : Rat))
  s2 := ((99860501 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((3385484749 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((8468067709 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((299713721 : Rat) / (1250000000 : Rat))
  s2_m_hi := ((598591247 : Rat) / (2500000000 : Rat))
  N0_hi := ((6508556873 : Rat) / (5000000000 : Rat))
  C_c := ((6505825649 : Rat) / (5000000000 : Rat))
  C_s := ((10365177 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((183253643326394520587703855548126227732955872268858176004980710390073883607228555868662392410060458276075461631657799612773509 : Rat) / (100000000 : Rat))
  n_pow_hi := ((140779010524284664585531903969194663409418729009093424763682827771030743395653722761958308324305137921214997327325545667181809 : Rat) / (100000000 : Rat))
  phi0_lo := ((13017112729 : Rat) / (10000000000 : Rat))
  r0 := ((109693421 : Rat) / (100000000 : Rat))
  c1 := ((12745659 : Rat) / (20000000 : Rat))
  k0 := ((58275109 : Rat) / (25000000 : Rat))
  val_u := ((4999420813 : Rat) / (5000000000 : Rat))
  one_plus_u := ((122250731 : Rat) / (100000000 : Rat))
  rho_mid := ((17762827 : Rat) / (20000000 : Rat))
  r_lam := ((4390852566991 : Rat) / (6250000000000 : Rat))
  p_star_short := ((730499 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 527 1000 (by decide) (by decide), rat_div_pos_of_nat 1024527 1024000 (by decide) (by decide), rat_div_pos_of_nat 99860501 100000000 (by decide) (by decide), rat_div_pos_of_nat 3385484749 2000000000 (by decide) (by decide), rat_div_pos_of_nat 299713721 1250000000 (by decide) (by decide), rat_div_pos_of_nat 6508556873 5000000000 (by decide) (by decide), rat_div_pos_of_nat 6505825649 5000000000 (by decide) (by decide), rat_div_pos_of_nat 10365177 10000000000 (by decide) (by decide), rat_div_pos_of_nat 13017112729 10000000000 (by decide) (by decide), rat_div_pos_of_nat 109693421 100000000 (by decide) (by decide), rat_div_pos_of_nat 12745659 20000000 (by decide) (by decide), rat_div_pos_of_nat 58275109 25000000 (by decide) (by decide), rat_div_pos_of_nat 4999420813 5000000000 (by decide) (by decide), rat_div_pos_of_nat 122250731 100000000 (by decide) (by decide), rat_div_pos_of_nat 17762827 20000000 (by decide) (by decide), rat_div_pos_of_nat 730499 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3385484749 2000000000 1024527 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024527 1024000 1024 8468067709 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 299713721 1250000000 99860501 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99860501 100000000 1024 598591247 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((6505825649 : Rat) / (5000000000 : Rat)) + ((10365177 : Rat) / (10000000000 : Rat)) * ((527 : Rat) / (1000 : Rat)) = (13017113746279 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 183253643326394520587703855548126227732955872268858176004980710390073883607228555868662392410060458276075461631657799612773509 100000000 13017113746279 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 6508556873 5000000000 1023 140779010524284664585531903969194663409418729009093424763682827771030743395653722761958308324305137921214997327325545667181809 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 109693421 100000000 57 13017112729 10000000000 20 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 17762827 20000000 4999420813 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 457 1250 20 4390852566991 6250000000000 57 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1461 : Rat) / (2000 : Rat)) - 1 / (((17544 * 57 : Nat) : Rat))) = (67375789 : Rat) / (250002000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 67375789 250002000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((4390852566991 : Rat) / (6250000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((122250731 : Rat) / (100000000 : Rat)) = (85885589764460317518091 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((730499 : Rat) / (1000000 : Rat)) * ((17762827 : Rat) / (20000000 : Rat)) = (12975727360673 : Rat) / (20000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 85885589764460317518091 100000000000000000000000 57 12975727360673 20000000000000 20 (by decide) (by decide) (by decide))

def sec8_sym_c1_red : KappaCert where
  p := ((2 : Rat) / (5 : Rat))
  mu := ((27 : Rat) / (50 : Rat))
  lam := ((539 : Rat) / (2000 : Rat))
  wn := 1
  wd := 5
  km := 1000000
  m0 := 1024
  p0 := 72
  eta0 := ((44 : Rat) / (125 : Rat))
  s1 := ((32011 : Rat) / (32000 : Rat))
  s2 := ((99977083 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((1421333937 : Rat) / (1000000000 : Rat))
  s1_m_hi := ((7109112603 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((7909917211 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((7908104497 : Rat) / (10000000000 : Rat))
  N0_hi := ((10432146471 : Rat) / (10000000000 : Rat))
  C_c := ((10431279771 : Rat) / (10000000000 : Rat))
  C_s := ((615567 : Rat) / (2500000000 : Rat))
  z_pow_lo := ((326298509177934064167352997 : Rat) / (50000000 : Rat))
  n_pow_hi := ((312781193021495357274787801 : Rat) / (50000000 : Rat))
  phi0_lo := ((10432164203 : Rat) / (10000000000 : Rat))
  r0 := ((123558341 : Rat) / (100000000 : Rat))
  c1 := ((7233027 : Rat) / (20000000 : Rat))
  k0 := ((569247 : Rat) / (5000000 : Rat))
  val_u := ((9997309037 : Rat) / (10000000000 : Rat))
  one_plus_u := ((35124679 : Rat) / (20000000 : Rat))
  rho_mid := ((37956141 : Rat) / (50000000 : Rat))
  r_lam := ((71082689573 : Rat) / (50000000000000 : Rat))
  p_star_short := ((399999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 44 125 (by decide) (by decide), rat_div_pos_of_nat 32011 32000 (by decide) (by decide), rat_div_pos_of_nat 99977083 100000000 (by decide) (by decide), rat_div_pos_of_nat 1421333937 1000000000 (by decide) (by decide), rat_div_pos_of_nat 7909917211 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10432146471 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10431279771 10000000000 (by decide) (by decide), rat_div_pos_of_nat 615567 2500000000 (by decide) (by decide), rat_div_pos_of_nat 10432164203 10000000000 (by decide) (by decide), rat_div_pos_of_nat 123558341 100000000 (by decide) (by decide), rat_div_pos_of_nat 7233027 20000000 (by decide) (by decide), rat_div_pos_of_nat 569247 5000000 (by decide) (by decide), rat_div_pos_of_nat 9997309037 10000000000 (by decide) (by decide), rat_div_pos_of_nat 35124679 20000000 (by decide) (by decide), rat_div_pos_of_nat 37956141 50000000 (by decide) (by decide), rat_div_pos_of_nat 399999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 1421333937 1000000000 32011 32000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 32011 32000 1024 7109112603 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 7909917211 10000000000 99977083 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99977083 100000000 1024 7908104497 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10431279771 : Rat) / (10000000000 : Rat)) + ((615567 : Rat) / (2500000000 : Rat)) * ((44 : Rat) / (125 : Rat)) = (1304018311167 : Rat) / (1250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 326298509177934064167352997 50000000 1304018311167 1250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 10432146471 10000000000 1023 312781193021495357274787801 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 123558341 100000000 1 10432164203 10000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 37956141 50000000 9997309037 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 539 2000 5 71082689573 50000000000000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((2 : Rat) / (5 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (600001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 600001 1000000 72 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((71082689573 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((35124679 : Rat) / (20000000 : Rat)) = (49935133074200566019 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((399999 : Rat) / (1000000 : Rat)) * ((37956141 : Rat) / (50000000 : Rat)) = (15182418443859 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 49935133074200566019 20000000000000000000000 1 15182418443859 50000000000000 5 (by decide) (by decide) (by decide))

def sec8_sym_c1_blue : KappaCert where
  p := ((3 : Rat) / (5 : Rat))
  mu := ((51 : Rat) / (100 : Rat))
  lam := ((539 : Rat) / (2000 : Rat))
  wn := 3
  wd := 4
  km := 333334
  m0 := 1024
  p0 := 42
  eta0 := ((403 : Rat) / (1000 : Rat))
  s1 := ((1024403 : Rat) / (1024000 : Rat))
  s2 := ((99940967 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((14955996681 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((2992376537 : Rat) / (2000000000 : Rat))
  s2_m1_lo := ((2732869073 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((5462511557 : Rat) / (10000000000 : Rat))
  N0_hi := ((2232424947 : Rat) / (2000000000 : Rat))
  C_c := ((10898324 : Rat) / (9765625 : Rat))
  C_s := ((5560689 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((781261171968414536567487420278052534801541180472631992317 : Rat) / (100000000 : Rat))
  n_pow_hi := ((349960821104886589040563732788394897037444509759736370383 : Rat) / (50000000 : Rat))
  phi0_lo := ((11162122253 : Rat) / (10000000000 : Rat))
  r0 := ((115787683 : Rat) / (100000000 : Rat))
  c1 := ((64757099 : Rat) / (100000000 : Rat))
  k0 := ((655687 : Rat) / (1562500 : Rat))
  val_u := ((9996899969 : Rat) / (10000000000 : Rat))
  one_plus_u := ((178669353 : Rat) / (100000000 : Rat))
  rho_mid := ((36398611 : Rat) / (50000000 : Rat))
  r_lam := ((3481569119983 : Rat) / (20000000000000 : Rat))
  p_star_short := ((599999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 403 1000 (by decide) (by decide), rat_div_pos_of_nat 1024403 1024000 (by decide) (by decide), rat_div_pos_of_nat 99940967 100000000 (by decide) (by decide), rat_div_pos_of_nat 14955996681 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2732869073 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2232424947 2000000000 (by decide) (by decide), rat_div_pos_of_nat 10898324 9765625 (by decide) (by decide), rat_div_pos_of_nat 5560689 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11162122253 10000000000 (by decide) (by decide), rat_div_pos_of_nat 115787683 100000000 (by decide) (by decide), rat_div_pos_of_nat 64757099 100000000 (by decide) (by decide), rat_div_pos_of_nat 655687 1562500 (by decide) (by decide), rat_div_pos_of_nat 9996899969 10000000000 (by decide) (by decide), rat_div_pos_of_nat 178669353 100000000 (by decide) (by decide), rat_div_pos_of_nat 36398611 50000000 (by decide) (by decide), rat_div_pos_of_nat 599999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 14955996681 10000000000 1024403 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024403 1024000 1024 2992376537 2000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2732869073 5000000000 99940967 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99940967 100000000 1024 5462511557 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10898324 : Rat) / (9765625 : Rat)) + ((5560689 : Rat) / (10000000000 : Rat)) * ((403 : Rat) / (1000 : Rat)) = (11162124733667 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 781261171968414536567487420278052534801541180472631992317 100000000 11162124733667 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2232424947 2000000000 1023 349960821104886589040563732788394897037444509759736370383 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 115787683 100000000 3 11162122253 10000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 36398611 50000000 9996899969 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 539 2000 4 3481569119983 20000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((3 : Rat) / (5 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (2000009 : Rat) / (5000010 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 2000009 5000010 42 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((3481569119983 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((178669353 : Rat) / (100000000 : Rat)) = (31102485104607277719303 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((599999 : Rat) / (1000000 : Rat)) * ((36398611 : Rat) / (50000000 : Rat)) = (21839130201389 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 31102485104607277719303 100000000000000000000000 3 21839130201389 50000000000000 4 (by decide) (by decide) (by decide))

def sec8_sym_c2_red : KappaCert where
  p := ((23 : Rat) / (50 : Rat))
  mu := ((11 : Rat) / (20 : Rat))
  lam := ((539 : Rat) / (2000 : Rat))
  wn := 1
  wd := 3
  km := 1000000
  m0 := 1024
  p0 := 61
  eta0 := ((191 : Rat) / (500 : Rat))
  s1 := ((512191 : Rat) / (512000 : Rat))
  s2 := ((49984111 : Rat) / (50000000 : Rat))
  s1_m1_lo := ((2929122731 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((3662769289 : Rat) / (2500000000 : Rat))
  s2_m1_lo := ((7224257703 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((7221961979 : Rat) / (10000000000 : Rat))
  N0_hi := ((2659836883 : Rat) / (2500000000 : Rat))
  C_c := ((10638074019 : Rat) / (10000000000 : Rat))
  C_s := ((833451 : Rat) / (2500000000 : Rat))
  z_pow_lo := ((45484681962876198500094686963892387 : Rat) / (12500000 : Rat))
  n_pow_hi := ((1710055292985621654239638636329157 : Rat) / (500000 : Rat))
  phi0_lo := ((10639346599 : Rat) / (10000000000 : Rat))
  r0 := ((15054103 : Rat) / (12500000 : Rat))
  c1 := ((9488587 : Rat) / (20000000 : Rat))
  k0 := ((729691 : Rat) / (4000000 : Rat))
  val_u := ((1249604951 : Rat) / (1250000000 : Rat))
  one_plus_u := ((182667999 : Rat) / (100000000 : Rat))
  rho_mid := ((2260891 : Rat) / (3125000 : Rat))
  r_lam := ((156590819 : Rat) / (8000000000 : Rat))
  p_star_short := ((459999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 191 500 (by decide) (by decide), rat_div_pos_of_nat 512191 512000 (by decide) (by decide), rat_div_pos_of_nat 49984111 50000000 (by decide) (by decide), rat_div_pos_of_nat 2929122731 2000000000 (by decide) (by decide), rat_div_pos_of_nat 7224257703 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2659836883 2500000000 (by decide) (by decide), rat_div_pos_of_nat 10638074019 10000000000 (by decide) (by decide), rat_div_pos_of_nat 833451 2500000000 (by decide) (by decide), rat_div_pos_of_nat 10639346599 10000000000 (by decide) (by decide), rat_div_pos_of_nat 15054103 12500000 (by decide) (by decide), rat_div_pos_of_nat 9488587 20000000 (by decide) (by decide), rat_div_pos_of_nat 729691 4000000 (by decide) (by decide), rat_div_pos_of_nat 1249604951 1250000000 (by decide) (by decide), rat_div_pos_of_nat 182667999 100000000 (by decide) (by decide), rat_div_pos_of_nat 2260891 3125000 (by decide) (by decide), rat_div_pos_of_nat 459999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 2929122731 2000000000 512191 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512191 512000 1024 3662769289 2500000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 7224257703 10000000000 49984111 50000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 49984111 50000000 1024 7221961979 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10638074019 : Rat) / (10000000000 : Rat)) + ((833451 : Rat) / (2500000000 : Rat)) * ((191 : Rat) / (500 : Rat)) = (332479610379 : Rat) / (312500000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 45484681962876198500094686963892387 12500000 332479610379 312500000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2659836883 2500000000 1023 1710055292985621654239638636329157 500000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 15054103 12500000 1 10639346599 10000000000 3 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 2260891 3125000 1249604951 1250000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 539 2000 3 156590819 8000000000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((23 : Rat) / (50 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (540001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 540001 1000000 61 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((156590819 : Rat) / (8000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((182667999 : Rat) / (100000000 : Rat)) = (3575516446062830292999 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((459999 : Rat) / (1000000 : Rat)) * ((2260891 : Rat) / (3125000 : Rat)) = (1040007599109 : Rat) / (3125000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 3575516446062830292999 100000000000000000000000 1 1040007599109 3125000000000 3 (by decide) (by decide) (by decide))

def sec8_sym_c2_blue : KappaCert where
  p := ((27 : Rat) / (50 : Rat))
  mu := ((47 : Rat) / (100 : Rat))
  lam := ((26909 : Rat) / (100000 : Rat))
  wn := 3
  wd := 4
  km := 333334
  m0 := 1024
  p0 := 49
  eta0 := ((47 : Rat) / (100 : Rat))
  s1 := ((102447 : Rat) / (102400 : Rat))
  s2 := ((99946119 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((3198175443 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((15998216779 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((5761707737 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((719825409 : Rat) / (1250000000 : Rat))
  N0_hi := ((11287984327 : Rat) / (10000000000 : Rat))
  C_c := ((451417961 : Rat) / (400000000 : Rat))
  C_s := ((2697139 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((15143338336772747875359231365319643591620277940078862796797381 : Rat) / (20000000 : Rat))
  n_pow_hi := ((33538597329440378169940505643549577113124713704965710759089179 : Rat) / (50000000 : Rat))
  phi0_lo := ((5643996033 : Rat) / (5000000000 : Rat))
  r0 := ((23506371 : Rat) / (20000000 : Rat))
  c1 := ((61289581 : Rat) / (100000000 : Rat))
  k0 := ((4497591 : Rat) / (10000000 : Rat))
  val_u := ((9996944491 : Rat) / (10000000000 : Rat))
  one_plus_u := ((33340997 : Rat) / (20000000 : Rat))
  rho_mid := ((4570623 : Rat) / (6250000 : Rat))
  r_lam := ((17372543651121 : Rat) / (100000000000000 : Rat))
  p_star_short := ((539999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 47 100 (by decide) (by decide), rat_div_pos_of_nat 102447 102400 (by decide) (by decide), rat_div_pos_of_nat 99946119 100000000 (by decide) (by decide), rat_div_pos_of_nat 3198175443 2000000000 (by decide) (by decide), rat_div_pos_of_nat 5761707737 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11287984327 10000000000 (by decide) (by decide), rat_div_pos_of_nat 451417961 400000000 (by decide) (by decide), rat_div_pos_of_nat 2697139 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5643996033 5000000000 (by decide) (by decide), rat_div_pos_of_nat 23506371 20000000 (by decide) (by decide), rat_div_pos_of_nat 61289581 100000000 (by decide) (by decide), rat_div_pos_of_nat 4497591 10000000 (by decide) (by decide), rat_div_pos_of_nat 9996944491 10000000000 (by decide) (by decide), rat_div_pos_of_nat 33340997 20000000 (by decide) (by decide), rat_div_pos_of_nat 4570623 6250000 (by decide) (by decide), rat_div_pos_of_nat 539999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3198175443 2000000000 102447 102400 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 102447 102400 1024 15998216779 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 5761707737 10000000000 99946119 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99946119 100000000 1024 719825409 1250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((451417961 : Rat) / (400000000 : Rat)) + ((2697139 : Rat) / (5000000000 : Rat)) * ((47 : Rat) / (100 : Rat)) = (564399216783 : Rat) / (500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 15143338336772747875359231365319643591620277940078862796797381 20000000 564399216783 500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11287984327 10000000000 1023 33538597329440378169940505643549577113124713704965710759089179 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 23506371 20000000 3 5643996033 5000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 4570623 6250000 9996944491 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 26909 100000 4 17372543651121 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((27 : Rat) / (50 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (5750024 : Rat) / (12500025 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 5750024 12500025 49 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((17372543651121 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((33340997 : Rat) / (20000000 : Rat)) = (5792179257543976417367 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((539999 : Rat) / (1000000 : Rat)) * ((4570623 : Rat) / (6250000 : Rat)) = (2468131849377 : Rat) / (6250000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 5792179257543976417367 20000000000000000000000 3 2468131849377 6250000000000 4 (by decide) (by decide) (by decide))

def sec8_sym_c3_red : KappaCert where
  p := ((49 : Rat) / (100 : Rat))
  mu := ((51 : Rat) / (100 : Rat))
  lam := ((5361 : Rat) / (20000 : Rat))
  wn := 1
  wd := 2
  km := 1000000
  m0 := 1024
  p0 := 56
  eta0 := ((87 : Rat) / (200 : Rat))
  s1 := ((204887 : Rat) / (204800 : Rat))
  s2 := ((19991837 : Rat) / (20000000 : Rat))
  s1_m1_lo := ((15441643907 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((15448203591 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((6586106871 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((51432959 : Rat) / (78125000 : Rat))
  N0_hi := ((10927154459 : Rat) / (10000000000 : Rat))
  C_c := ((10925311163 : Rat) / (10000000000 : Rat))
  C_s := ((66211 : Rat) / (156250000 : Rat))
  z_pow_lo := ((53986195732515143548575227333296827133446035041 : Rat) / (20000000 : Rat))
  n_pow_hi := ((24702727346207183040460531900158064331419252039 : Rat) / (10000000 : Rat))
  phi0_lo := ((2731793011 : Rat) / (2500000000 : Rat))
  r0 := ((7462693 : Rat) / (6250000 : Rat))
  c1 := ((53780103 : Rat) / (100000000 : Rat))
  k0 := ((3578983 : Rat) / (12500000 : Rat))
  val_u := ((4998416611 : Rat) / (5000000000 : Rat))
  one_plus_u := ((174575313 : Rat) / (100000000 : Rat))
  rho_mid := ((36150601 : Rat) / (50000000 : Rat))
  r_lam := ((28740321 : Rat) / (400000000 : Rat))
  p_star_short := ((489999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 87 200 (by decide) (by decide), rat_div_pos_of_nat 204887 204800 (by decide) (by decide), rat_div_pos_of_nat 19991837 20000000 (by decide) (by decide), rat_div_pos_of_nat 15441643907 10000000000 (by decide) (by decide), rat_div_pos_of_nat 6586106871 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10927154459 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10925311163 10000000000 (by decide) (by decide), rat_div_pos_of_nat 66211 156250000 (by decide) (by decide), rat_div_pos_of_nat 2731793011 2500000000 (by decide) (by decide), rat_div_pos_of_nat 7462693 6250000 (by decide) (by decide), rat_div_pos_of_nat 53780103 100000000 (by decide) (by decide), rat_div_pos_of_nat 3578983 12500000 (by decide) (by decide), rat_div_pos_of_nat 4998416611 5000000000 (by decide) (by decide), rat_div_pos_of_nat 174575313 100000000 (by decide) (by decide), rat_div_pos_of_nat 36150601 50000000 (by decide) (by decide), rat_div_pos_of_nat 489999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 15441643907 10000000000 204887 204800 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204887 204800 1024 15448203591 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 6586106871 10000000000 19991837 20000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 19991837 20000000 1024 51432959 78125000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10925311163 : Rat) / (10000000000 : Rat)) + ((66211 : Rat) / (156250000 : Rat)) * ((87 : Rat) / (200 : Rat)) = (273178861931 : Rat) / (250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 53986195732515143548575227333296827133446035041 20000000 273178861931 250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 10927154459 10000000000 1023 24702727346207183040460531900158064331419252039 10000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 7462693 6250000 1 2731793011 2500000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 36150601 50000000 4998416611 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 5361 20000 2 28740321 400000000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((49 : Rat) / (100 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (510001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 510001 1000000 56 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((28740321 : Rat) / (400000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((174575313 : Rat) / (100000000 : Rat)) = (12543376335738857075313 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((489999 : Rat) / (1000000 : Rat)) * ((36150601 : Rat) / (50000000 : Rat)) = (17713758339399 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 12543376335738857075313 100000000000000000000000 1 17713758339399 50000000000000 2 (by decide) (by decide) (by decide))

def sec8_sym_c3_blue : KappaCert where
  p := ((51 : Rat) / (100 : Rat))
  mu := ((11 : Rat) / (25 : Rat))
  lam := ((26679 : Rat) / (100000 : Rat))
  wn := 3
  wd := 4
  km := 333334
  m0 := 1024
  p0 := 53
  eta0 := ((127 : Rat) / (250 : Rat))
  s1 := ((256127 : Rat) / (256000 : Rat))
  s2 := ((19989673 : Rat) / (20000000 : Rat))
  s1_m1_lo := ((3321861251 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((16617546029 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((1179139233 : Rat) / (2000000000 : Rat))
  s2_m_hi := ((5892651923 : Rat) / (10000000000 : Rat))
  N0_hi := ((11362337193 : Rat) / (10000000000 : Rat))
  C_c := ((11359626597 : Rat) / (10000000000 : Rat))
  C_s := ((5335869 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((62935918884368242759411646207013882880169766243901700773937826963 : Rat) / (100000000 : Rat))
  n_pow_hi := ((11077962826406007249739075220778391618099192786643123776684273639 : Rat) / (20000000 : Rat))
  phi0_lo := ((11362362119 : Rat) / (10000000000 : Rat))
  r0 := ((118565453 : Rat) / (100000000 : Rat))
  c1 := ((57878643 : Rat) / (100000000 : Rat))
  k0 := ((23642581 : Rat) / (50000000 : Rat))
  val_u := ((2499263039 : Rat) / (2500000000 : Rat))
  one_plus_u := ((158565369 : Rat) / (100000000 : Rat))
  rho_mid := ((18485231 : Rat) / (25000000 : Rat))
  r_lam := ((8587420583251 : Rat) / (50000000000000 : Rat))
  p_star_short := ((509999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 127 250 (by decide) (by decide), rat_div_pos_of_nat 256127 256000 (by decide) (by decide), rat_div_pos_of_nat 19989673 20000000 (by decide) (by decide), rat_div_pos_of_nat 3321861251 2000000000 (by decide) (by decide), rat_div_pos_of_nat 1179139233 2000000000 (by decide) (by decide), rat_div_pos_of_nat 11362337193 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11359626597 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5335869 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11362362119 10000000000 (by decide) (by decide), rat_div_pos_of_nat 118565453 100000000 (by decide) (by decide), rat_div_pos_of_nat 57878643 100000000 (by decide) (by decide), rat_div_pos_of_nat 23642581 50000000 (by decide) (by decide), rat_div_pos_of_nat 2499263039 2500000000 (by decide) (by decide), rat_div_pos_of_nat 158565369 100000000 (by decide) (by decide), rat_div_pos_of_nat 18485231 25000000 (by decide) (by decide), rat_div_pos_of_nat 509999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3321861251 2000000000 256127 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256127 256000 1024 16617546029 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 1179139233 2000000000 19989673 20000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 19989673 20000000 1024 5892651923 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((11359626597 : Rat) / (10000000000 : Rat)) + ((5335869 : Rat) / (10000000000 : Rat)) * ((127 : Rat) / (250 : Rat)) = (2840584304613 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 62935918884368242759411646207013882880169766243901700773937826963 100000000 2840584304613 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11362337193 10000000000 1023 11077962826406007249739075220778391618099192786643123776684273639 20000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 118565453 100000000 3 11362362119 10000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 18485231 25000000 2499263039 2500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 26679 100000 4 8587420583251 50000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((51 : Rat) / (100 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (24500099 : Rat) / (50000100 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 24500099 50000100 53 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((8587420583251 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((158565369 : Rat) / (100000000 : Rat)) = (27233350270827959257749 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((509999 : Rat) / (1000000 : Rat)) * ((18485231 : Rat) / (25000000 : Rat)) = (9427449324769 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 27233350270827959257749 100000000000000000000000 3 9427449324769 25000000000000 4 (by decide) (by decide) (by decide))

def sec8_desc_high_cert : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((11 : Rat) / (100 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 5
  wd := 2
  km := 200000
  m0 := 1024
  p0 := 31
  eta0 := ((261 : Rat) / (500 : Rat))
  s1 := ((512261 : Rat) / (512000 : Rat))
  s2 := ((3994487 : Rat) / (4000000 : Rat))
  s1_m1_lo := ((842156159 : Rat) / (500000000 : Rat))
  s1_m_hi := ((8425854613 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((609795549 : Rat) / (2500000000 : Rat))
  s2_m_hi := ((1217910197 : Rat) / (5000000000 : Rat))
  N0_hi := ((6479702413 : Rat) / (5000000000 : Rat))
  C_c := ((1295404471 : Rat) / (1000000000 : Rat))
  C_s := ((513421 : Rat) / (500000000 : Rat))
  z_pow_lo := ((1936858542067626636152013756777853096071489969649070365000768493396305137477850529167929216997095163089873481078495509754993 : Rat) / (100000000 : Rat))
  n_pow_hi := ((1494558341517567094958369477895719730221212906089817675817131476764139407800090021958724475443250782161761498397501079036207 : Rat) / (100000000 : Rat))
  phi0_lo := ((12959402751 : Rat) / (10000000000 : Rat))
  r0 := ((27731541 : Rat) / (25000000 : Rat))
  c1 := ((7638713 : Rat) / (25000000 : Rat))
  k0 := ((5634157 : Rat) / (2500000 : Rat))
  val_u := ((9999420349 : Rat) / (10000000000 : Rat))
  one_plus_u := ((1733189 : Rat) / (1562500 : Rat))
  rho_mid := ((18847387 : Rat) / (20000000 : Rat))
  r_lam := ((15491146627957 : Rat) / (20000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 261 500 (by decide) (by decide), rat_div_pos_of_nat 512261 512000 (by decide) (by decide), rat_div_pos_of_nat 3994487 4000000 (by decide) (by decide), rat_div_pos_of_nat 842156159 500000000 (by decide) (by decide), rat_div_pos_of_nat 609795549 2500000000 (by decide) (by decide), rat_div_pos_of_nat 6479702413 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1295404471 1000000000 (by decide) (by decide), rat_div_pos_of_nat 513421 500000000 (by decide) (by decide), rat_div_pos_of_nat 12959402751 10000000000 (by decide) (by decide), rat_div_pos_of_nat 27731541 25000000 (by decide) (by decide), rat_div_pos_of_nat 7638713 25000000 (by decide) (by decide), rat_div_pos_of_nat 5634157 2500000 (by decide) (by decide), rat_div_pos_of_nat 9999420349 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1733189 1562500 (by decide) (by decide), rat_div_pos_of_nat 18847387 20000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 842156159 500000000 512261 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512261 512000 1024 8425854613 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 609795549 2500000000 3994487 4000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 3994487 4000000 1024 1217910197 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1295404471 : Rat) / (1000000000 : Rat)) + ((513421 : Rat) / (500000000 : Rat)) * ((261 : Rat) / (500 : Rat)) = (323985120631 : Rat) / (250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1936858542067626636152013756777853096071489969649070365000768493396305137477850529167929216997095163089873481078495509754993 100000000 323985120631 250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 6479702413 5000000000 1023 1494558341517567094958369477895719730221212906089817675817131476764139407800090021958724475443250782161761498397501079036207 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 27731541 25000000 5 12959402751 10000000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 18847387 20000000 9999420349 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 2 15491146627957 20000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((15491146627957 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((1733189 : Rat) / (1562500 : Rat)) = (1342454246648109976839 : Rat) / (1562500000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((18847387 : Rat) / (20000000 : Rat)) = (13758573662613 : Rat) / (20000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 1342454246648109976839 1562500000000000000000 5 13758573662613 20000000000000 2 (by decide) (by decide) (by decide))

def sec8_end_cert_1 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 5
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((267 : Rat) / (1000 : Rat))
  s1 := ((1024267 : Rat) / (1024000 : Rat))
  s2 := ((99929503 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((13056545537 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((1305994993 : Rat) / (1000000000 : Rat))
  s2_m1_lo := ((194421 : Rat) / (400000 : Rat))
  s2_m_hi := ((1214274619 : Rat) / (2500000000 : Rat))
  N0_hi := ((2169034367 : Rat) / (2000000000 : Rat))
  C_c := ((2168722359 : Rat) / (2000000000 : Rat))
  C_s := ((2921429 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((120812579694863780897445809373654322521922071 : Rat) / (100000000 : Rat))
  n_pow_hi := ((22279507661212379180339861433923954594887621 : Rat) / (20000000 : Rat))
  phi0_lo := ((1084517391 : Rat) / (1000000000 : Rat))
  r0 := ((122487367 : Rat) / (100000000 : Rat))
  c1 := ((2604549 : Rat) / (20000000 : Rat))
  k0 := ((16391393 : Rat) / (50000000 : Rat))
  val_u := ((78120569 : Rat) / (78125000 : Rat))
  one_plus_u := ((24401667 : Rat) / (20000000 : Rat))
  rho_mid := ((47178739 : Rat) / (50000000 : Rat))
  r_lam := ((10128725715801 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 267 1000 (by decide) (by decide), rat_div_pos_of_nat 1024267 1024000 (by decide) (by decide), rat_div_pos_of_nat 99929503 100000000 (by decide) (by decide), rat_div_pos_of_nat 13056545537 10000000000 (by decide) (by decide), rat_div_pos_of_nat 194421 400000 (by decide) (by decide), rat_div_pos_of_nat 2169034367 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2168722359 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2921429 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1084517391 1000000000 (by decide) (by decide), rat_div_pos_of_nat 122487367 100000000 (by decide) (by decide), rat_div_pos_of_nat 2604549 20000000 (by decide) (by decide), rat_div_pos_of_nat 16391393 50000000 (by decide) (by decide), rat_div_pos_of_nat 78120569 78125000 (by decide) (by decide), rat_div_pos_of_nat 24401667 20000000 (by decide) (by decide), rat_div_pos_of_nat 47178739 50000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 13056545537 10000000000 1024267 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024267 1024000 1024 1305994993 1000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 194421 400000 99929503 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99929503 100000000 1024 1214274619 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2168722359 : Rat) / (2000000000 : Rat)) + ((2921429 : Rat) / (5000000000 : Rat)) * ((267 : Rat) / (1000 : Rat)) = (5422585919043 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 120812579694863780897445809373654322521922071 100000000 5422585919043 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2169034367 2000000000 1023 22279507661212379180339861433923954594887621 20000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 122487367 100000000 2 1084517391 1000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 47178739 50000000 78120569 78125000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 10128725715801 50000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((10128725715801 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((24401667 : Rat) / (20000000 : Rat)) = (4943155841026277207007 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((47178739 : Rat) / (50000000 : Rat)) = (34440432291261 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 4943155841026277207007 20000000000000000000000 2 34440432291261 50000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_2 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((13 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 5
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((131 : Rat) / (500 : Rat))
  s1 := ((512131 : Rat) / (512000 : Rat))
  s2 := ((99930823 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((12991505937 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((12994829937 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((4926651231 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((4923243123 : Rat) / (10000000000 : Rat))
  N0_hi := ((5407746713 : Rat) / (5000000000 : Rat))
  C_c := ((10813987101 : Rat) / (10000000000 : Rat))
  C_s := ((5749351 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((7302137066411833666106680629883387495958487 : Rat) / (100000000 : Rat))
  n_pow_hi := ((210985913571896689823580842254063400695073 : Rat) / (3125000 : Rat))
  phi0_lo := ((432619897 : Rat) / (400000000 : Rat))
  r0 := ((121651157 : Rat) / (100000000 : Rat))
  c1 := ((15705243 : Rat) / (100000000 : Rat))
  k0 := ((3157787 : Rat) / (10000000 : Rat))
  val_u := ((62495553 : Rat) / (62500000 : Rat))
  one_plus_u := ((15832747 : Rat) / (12500000 : Rat))
  rho_mid := ((9297289 : Rat) / (10000000 : Rat))
  r_lam := ((10128725715801 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 131 500 (by decide) (by decide), rat_div_pos_of_nat 512131 512000 (by decide) (by decide), rat_div_pos_of_nat 99930823 100000000 (by decide) (by decide), rat_div_pos_of_nat 12991505937 10000000000 (by decide) (by decide), rat_div_pos_of_nat 4926651231 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5407746713 5000000000 (by decide) (by decide), rat_div_pos_of_nat 10813987101 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5749351 10000000000 (by decide) (by decide), rat_div_pos_of_nat 432619897 400000000 (by decide) (by decide), rat_div_pos_of_nat 121651157 100000000 (by decide) (by decide), rat_div_pos_of_nat 15705243 100000000 (by decide) (by decide), rat_div_pos_of_nat 3157787 10000000 (by decide) (by decide), rat_div_pos_of_nat 62495553 62500000 (by decide) (by decide), rat_div_pos_of_nat 15832747 12500000 (by decide) (by decide), rat_div_pos_of_nat 9297289 10000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 12991505937 10000000000 512131 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512131 512000 1024 12994829937 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 4926651231 10000000000 99930823 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99930823 100000000 1024 4923243123 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10813987101 : Rat) / (10000000000 : Rat)) + ((5749351 : Rat) / (10000000000 : Rat)) * ((131 : Rat) / (500 : Rat)) = (5407746715481 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 7302137066411833666106680629883387495958487 100000000 5407746715481 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5407746713 5000000000 1023 210985913571896689823580842254063400695073 3125000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 121651157 100000000 2 432619897 400000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 9297289 10000000 62495553 62500000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 10128725715801 50000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((10128725715801 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((15832747 : Rat) / (12500000 : Rat)) = (3207311033813438539687 : Rat) / (12500000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((9297289 : Rat) / (10000000 : Rat)) = (6787011672711 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 3207311033813438539687 12500000000000000000000 2 6787011672711 10000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_3 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((3 : Rat) / (10 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 5
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((129 : Rat) / (500 : Rat))
  s1 := ((512129 : Rat) / (512000 : Rat))
  s2 := ((99931879 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((6469853689 : Rat) / (5000000000 : Rat))
  s1_m_hi := ((12942967579 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2490099363 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((995361233 : Rat) / (2000000000 : Rat))
  N0_hi := ((337253001 : Rat) / (312500000 : Rat))
  C_c := ((5395316041 : Rat) / (5000000000 : Rat))
  C_s := ((5674251 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((158990323940830514631995103589867504089811 : Rat) / (20000000 : Rat))
  n_pow_hi := ((736604926051530579295075847912554866599387 : Rat) / (100000000 : Rat))
  phi0_lo := ((674506367 : Rat) / (625000000 : Rat))
  r0 := ((120994349 : Rat) / (100000000 : Rat))
  c1 := ((18421011 : Rat) / (100000000 : Rat))
  k0 := ((7518399 : Rat) / (25000000 : Rat))
  val_u := ((2499792531 : Rat) / (2500000000 : Rat))
  one_plus_u := ((132996003 : Rat) / (100000000 : Rat))
  rho_mid := ((18370561 : Rat) / (20000000 : Rat))
  r_lam := ((10128725715801 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 129 500 (by decide) (by decide), rat_div_pos_of_nat 512129 512000 (by decide) (by decide), rat_div_pos_of_nat 99931879 100000000 (by decide) (by decide), rat_div_pos_of_nat 6469853689 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2490099363 5000000000 (by decide) (by decide), rat_div_pos_of_nat 337253001 312500000 (by decide) (by decide), rat_div_pos_of_nat 5395316041 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5674251 10000000000 (by decide) (by decide), rat_div_pos_of_nat 674506367 625000000 (by decide) (by decide), rat_div_pos_of_nat 120994349 100000000 (by decide) (by decide), rat_div_pos_of_nat 18421011 100000000 (by decide) (by decide), rat_div_pos_of_nat 7518399 25000000 (by decide) (by decide), rat_div_pos_of_nat 2499792531 2500000000 (by decide) (by decide), rat_div_pos_of_nat 132996003 100000000 (by decide) (by decide), rat_div_pos_of_nat 18370561 20000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 6469853689 5000000000 512129 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512129 512000 1024 12942967579 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2490099363 5000000000 99931879 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99931879 100000000 1024 995361233 2000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5395316041 : Rat) / (5000000000 : Rat)) + ((5674251 : Rat) / (10000000000 : Rat)) * ((129 : Rat) / (500 : Rat)) = (5396048019379 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 158990323940830514631995103589867504089811 20000000 5396048019379 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 337253001 312500000 1023 736604926051530579295075847912554866599387 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 120994349 100000000 2 674506367 625000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 18370561 20000000 2499792531 2500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 10128725715801 50000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((10128725715801 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((132996003 : Rat) / (100000000 : Rat)) = (26941600713697071864063 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((18370561 : Rat) / (20000000 : Rat)) = (13410491159439 : Rat) / (20000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 26941600713697071864063 100000000000000000000000 2 13410491159439 20000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_4 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((17 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 5
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((253 : Rat) / (1000 : Rat))
  s1 := ((1024253 : Rat) / (1024000 : Rat))
  s2 := ((99933199 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((3218812307 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((12878430321 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2523975733 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((1008915877 : Rat) / (2000000000 : Rat))
  N0_hi := ((2152656547 : Rat) / (2000000000 : Rat))
  C_c := ((2690467751 : Rat) / (2500000000 : Rat))
  C_s := ((5579999 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((51454458005410473077341976627323221998997 : Rat) / (100000000 : Rat))
  n_pow_hi := ((47805503630437960299616173725476696537123 : Rat) / (100000000 : Rat))
  phi0_lo := ((2152658123 : Rat) / (2000000000 : Rat))
  r0 := ((120188431 : Rat) / (100000000 : Rat))
  c1 := ((10657539 : Rat) / (50000000 : Rat))
  k0 := ((28732737 : Rat) / (100000000 : Rat))
  val_u := ((624938649 : Rat) / (625000000 : Rat))
  one_plus_u := ((139200361 : Rat) / (100000000 : Rat))
  rho_mid := ((22609121 : Rat) / (25000000 : Rat))
  r_lam := ((10128725715801 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 253 1000 (by decide) (by decide), rat_div_pos_of_nat 1024253 1024000 (by decide) (by decide), rat_div_pos_of_nat 99933199 100000000 (by decide) (by decide), rat_div_pos_of_nat 3218812307 2500000000 (by decide) (by decide), rat_div_pos_of_nat 2523975733 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2152656547 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2690467751 2500000000 (by decide) (by decide), rat_div_pos_of_nat 5579999 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2152658123 2000000000 (by decide) (by decide), rat_div_pos_of_nat 120188431 100000000 (by decide) (by decide), rat_div_pos_of_nat 10657539 50000000 (by decide) (by decide), rat_div_pos_of_nat 28732737 100000000 (by decide) (by decide), rat_div_pos_of_nat 624938649 625000000 (by decide) (by decide), rat_div_pos_of_nat 139200361 100000000 (by decide) (by decide), rat_div_pos_of_nat 22609121 25000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3218812307 2500000000 1024253 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024253 1024000 1024 12878430321 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2523975733 5000000000 99933199 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99933199 100000000 1024 1008915877 2000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2690467751 : Rat) / (2500000000 : Rat)) + ((5579999 : Rat) / (10000000000 : Rat)) * ((253 : Rat) / (1000 : Rat)) = (10763282743747 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 51454458005410473077341976627323221998997 100000000 10763282743747 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2152656547 2000000000 1023 47805503630437960299616173725476696537123 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 120188431 100000000 2 2152658123 2000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 22609121 25000000 624938649 625000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 10128725715801 50000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((10128725715801 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((139200361 : Rat) / (100000000 : Rat)) = (28198445522189791283581 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((22609121 : Rat) / (25000000 : Rat)) = (16504635720879 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 28198445522189791283581 100000000000000000000000 2 16504635720879 25000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_5 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((19 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 5
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((31 : Rat) / (125 : Rat))
  s1 := ((128031 : Rat) / (128000 : Rat))
  s2 := ((2498363 : Rat) / (2500000 : Rat))
  s1_m1_lo := ((640555593 : Rat) / (500000000 : Rat))
  s1_m_hi := ((1601776819 : Rat) / (1250000000 : Rat))
  s2_m1_lo := ((5116677409 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((511332701 : Rat) / (1000000000 : Rat))
  N0_hi := ((2146993443 : Rat) / (2000000000 : Rat))
  C_c := ((10733606863 : Rat) / (10000000000 : Rat))
  C_s := ((2742641 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((3466886908414666665189212238543482539699 : Rat) / (100000000 : Rat))
  n_pow_hi := ((1614763939913412785874179995822284848473 : Rat) / (50000000 : Rat))
  phi0_lo := ((10734964027 : Rat) / (10000000000 : Rat))
  r0 := ((59699609 : Rat) / (50000000 : Rat))
  c1 := ((24330101 : Rat) / (100000000 : Rat))
  k0 := ((1707321 : Rat) / (6250000 : Rat))
  val_u := ((999886213 : Rat) / (1000000000 : Rat))
  one_plus_u := ((73205787 : Rat) / (50000000 : Rat))
  rho_mid := ((89000827 : Rat) / (100000000 : Rat))
  r_lam := ((10128725715801 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 31 125 (by decide) (by decide), rat_div_pos_of_nat 128031 128000 (by decide) (by decide), rat_div_pos_of_nat 2498363 2500000 (by decide) (by decide), rat_div_pos_of_nat 640555593 500000000 (by decide) (by decide), rat_div_pos_of_nat 5116677409 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2146993443 2000000000 (by decide) (by decide), rat_div_pos_of_nat 10733606863 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2742641 5000000000 (by decide) (by decide), rat_div_pos_of_nat 10734964027 10000000000 (by decide) (by decide), rat_div_pos_of_nat 59699609 50000000 (by decide) (by decide), rat_div_pos_of_nat 24330101 100000000 (by decide) (by decide), rat_div_pos_of_nat 1707321 6250000 (by decide) (by decide), rat_div_pos_of_nat 999886213 1000000000 (by decide) (by decide), rat_div_pos_of_nat 73205787 50000000 (by decide) (by decide), rat_div_pos_of_nat 89000827 100000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 640555593 500000000 128031 128000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 128031 128000 1024 1601776819 1250000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 5116677409 10000000000 2498363 2500000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 2498363 2500000 1024 511332701 1000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((10733606863 : Rat) / (10000000000 : Rat)) + ((2742641 : Rat) / (5000000000 : Rat)) * ((31 : Rat) / (125 : Rat)) = (1341870901617 : Rat) / (1250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 3466886908414666665189212238543482539699 100000000 1341870901617 1250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2146993443 2000000000 1023 1614763939913412785874179995822284848473 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 59699609 50000000 2 10734964027 10000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 89000827 100000000 999886213 1000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 10128725715801 50000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((10128725715801 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((73205787 : Rat) / (50000000 : Rat)) = (14829626746647084013527 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((89000827 : Rat) / (100000000 : Rat)) = (64970514709173 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 14829626746647084013527 50000000000000000000000 2 64970514709173 100000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_6 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((3 : Rat) / (10 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 3
  wd := 5
  km := 333334
  m0 := 1024
  p0 := 31
  eta0 := ((3 : Rat) / (10 : Rat))
  s1 := ((10243 : Rat) / (10240 : Rat))
  s2 := ((9992079 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((1686755209 : Rat) / (1250000000 : Rat))
  s1_m_hi := ((2699599001 : Rat) / (2000000000 : Rat))
  s2_m1_lo := ((2222868583 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((2221107849 : Rat) / (5000000000 : Rat))
  N0_hi := ((11052925537 : Rat) / (10000000000 : Rat))
  C_c := ((11050990407 : Rat) / (10000000000 : Rat))
  C_s := ((3225221 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((16583194042249445695382605343267750495258819197283849 : Rat) / (50000000 : Rat))
  n_pow_hi := ((15003439580064558318288813771436033348584927987791009 : Rat) / (50000000 : Rat))
  phi0_lo := ((5526463547 : Rat) / (5000000000 : Rat))
  r0 := ((5907887 : Rat) / (5000000 : Rat))
  c1 := ((12745831 : Rat) / (50000000 : Rat))
  k0 := ((1796383 : Rat) / (4000000 : Rat))
  val_u := ((4999491829 : Rat) / (5000000000 : Rat))
  one_plus_u := ((133588221 : Rat) / (100000000 : Rat))
  rho_mid := ((22528859 : Rat) / (25000000 : Rat))
  r_lam := ((34492383349837 : Rat) / (100000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 3 10 (by decide) (by decide), rat_div_pos_of_nat 10243 10240 (by decide) (by decide), rat_div_pos_of_nat 9992079 10000000 (by decide) (by decide), rat_div_pos_of_nat 1686755209 1250000000 (by decide) (by decide), rat_div_pos_of_nat 2222868583 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11052925537 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11050990407 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3225221 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5526463547 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5907887 5000000 (by decide) (by decide), rat_div_pos_of_nat 12745831 50000000 (by decide) (by decide), rat_div_pos_of_nat 1796383 4000000 (by decide) (by decide), rat_div_pos_of_nat 4999491829 5000000000 (by decide) (by decide), rat_div_pos_of_nat 133588221 100000000 (by decide) (by decide), rat_div_pos_of_nat 22528859 25000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 1686755209 1250000000 10243 10240 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 10243 10240 1024 2699599001 2000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2222868583 5000000000 9992079 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9992079 10000000 1024 2221107849 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((11050990407 : Rat) / (10000000000 : Rat)) + ((3225221 : Rat) / (5000000000 : Rat)) * ((3 : Rat) / (10 : Rat)) = (27632313849 : Rat) / (25000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 16583194042249445695382605343267750495258819197283849 50000000 27632313849 25000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11052925537 10000000000 1023 15003439580064558318288813771436033348584927987791009 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 5907887 5000000 3 5526463547 5000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 22528859 25000000 4999491829 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 5 34492383349837 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (13500077 : Rat) / (50000100 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 13500077 50000100 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((34492383349837 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((133588221 : Rat) / (100000000 : Rat)) = (46077761297547588287991 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((22528859 : Rat) / (25000000 : Rat)) = (16446044541141 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 46077761297547588287991 100000000000000000000000 3 16446044541141 25000000000000 5 (by decide) (by decide) (by decide))

def sec8_end_cert_7 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((17 : Rat) / (50 : Rat))
  lam := ((5267 : Rat) / (10000 : Rat))
  wn := 3
  wd := 5
  km := 333334
  m0 := 1024
  p0 := 31
  eta0 := ((59 : Rat) / (200 : Rat))
  s1 := ((204859 : Rat) / (204800 : Rat))
  s2 := ((9992211 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((6713412449 : Rat) / (5000000000 : Rat))
  s1_m_hi := ((13430692979 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2253112811 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((1125678931 : Rat) / (2500000000 : Rat))
  N0_hi := ((11020130193 : Rat) / (10000000000 : Rat))
  C_c := ((2754563543 : Rat) / (2500000000 : Rat))
  C_s := ((3179701 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((1582001389187810880750874918823361296405885882576573 : Rat) / (100000000 : Rat))
  n_pow_hi := ((1435555642945424239776392667387589322711188207035613 : Rat) / (100000000 : Rat))
  phi0_lo := ((11020131743 : Rat) / (10000000000 : Rat))
  r0 := ((29393501 : Rat) / (25000000 : Rat))
  c1 := ((7340563 : Rat) / (25000000 : Rat))
  k0 := ((42674143 : Rat) / (100000000 : Rat))
  val_u := ((9998823881 : Rat) / (10000000000 : Rat))
  one_plus_u := ((140583827 : Rat) / (100000000 : Rat))
  rho_mid := ((88652879 : Rat) / (100000000 : Rat))
  r_lam := ((34350958830603 : Rat) / (100000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 59 200 (by decide) (by decide), rat_div_pos_of_nat 204859 204800 (by decide) (by decide), rat_div_pos_of_nat 9992211 10000000 (by decide) (by decide), rat_div_pos_of_nat 6713412449 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2253112811 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11020130193 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2754563543 2500000000 (by decide) (by decide), rat_div_pos_of_nat 3179701 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11020131743 10000000000 (by decide) (by decide), rat_div_pos_of_nat 29393501 25000000 (by decide) (by decide), rat_div_pos_of_nat 7340563 25000000 (by decide) (by decide), rat_div_pos_of_nat 42674143 100000000 (by decide) (by decide), rat_div_pos_of_nat 9998823881 10000000000 (by decide) (by decide), rat_div_pos_of_nat 140583827 100000000 (by decide) (by decide), rat_div_pos_of_nat 88652879 100000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 6713412449 5000000000 204859 204800 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204859 204800 1024 13430692979 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2253112811 5000000000 9992211 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9992211 10000000 1024 1125678931 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2754563543 : Rat) / (2500000000 : Rat)) + ((3179701 : Rat) / (5000000000 : Rat)) * ((59 : Rat) / (200 : Rat)) = (1102013019559 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1582001389187810880750874918823361296405885882576573 100000000 1102013019559 1000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11020130193 10000000000 1023 1435555642945424239776392667387589322711188207035613 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 29393501 25000000 3 11020131743 10000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 88652879 100000000 9998823881 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 5267 10000 5 34350958830603 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (13500077 : Rat) / (50000100 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 13500077 50000100 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((34350958830603 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((140583827 : Rat) / (100000000 : Rat)) = (48291892535256285160637 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((88652879 : Rat) / (100000000 : Rat)) = (64716513017121 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 48291892535256285160637 100000000000000000000000 3 64716513017121 100000000000000 5 (by decide) (by decide) (by decide))

def sec8_dense_cert_1 : KappaCert where
  p := ((37 : Rat) / (50 : Rat))
  mu := ((13 : Rat) / (50 : Rat))
  lam := ((1031 : Rat) / (2000 : Rat))
  wn := 1
  wd := 1
  km := 1000000
  m0 := 1024
  p0 := 30
  eta0 := ((89 : Rat) / (250 : Rat))
  s1 := ((256089 : Rat) / (256000 : Rat))
  s2 := ((24975263 : Rat) / (25000000 : Rat))
  s1_m1_lo := ((2854046227 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((14275192271 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((3632226887 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((453579109 : Rat) / (1250000000 : Rat))
  N0_hi := ((11507076181 : Rat) / (10000000000 : Rat))
  C_c := ((179755303 : Rat) / (156250000 : Rat))
  C_s := ((7687609 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((13400407503740752256981544592202272328928186902984923251231543494826649 : Rat) / (50000000 : Rat))
  n_pow_hi := ((37265161093398248281798681862895587925135338510653883749936055875481 : Rat) / (160000 : Rat))
  phi0_lo := ((11507074829 : Rat) / (10000000000 : Rat))
  r0 := ((28767687 : Rat) / (25000000 : Rat))
  c1 := ((33027991 : Rat) / (100000000 : Rat))
  k0 := ((3101889 : Rat) / (4000000 : Rat))
  val_u := ((4999483127 : Rat) / (5000000000 : Rat))
  one_plus_u := ((128940349 : Rat) / (100000000 : Rat))
  rho_mid := ((44977481 : Rat) / (50000000 : Rat))
  r_lam := ((1031 : Rat) / (2000 : Rat))
  p_star_short := ((739999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 89 250 (by decide) (by decide), rat_div_pos_of_nat 256089 256000 (by decide) (by decide), rat_div_pos_of_nat 24975263 25000000 (by decide) (by decide), rat_div_pos_of_nat 2854046227 2000000000 (by decide) (by decide), rat_div_pos_of_nat 3632226887 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11507076181 10000000000 (by decide) (by decide), rat_div_pos_of_nat 179755303 156250000 (by decide) (by decide), rat_div_pos_of_nat 7687609 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11507074829 10000000000 (by decide) (by decide), rat_div_pos_of_nat 28767687 25000000 (by decide) (by decide), rat_div_pos_of_nat 33027991 100000000 (by decide) (by decide), rat_div_pos_of_nat 3101889 4000000 (by decide) (by decide), rat_div_pos_of_nat 4999483127 5000000000 (by decide) (by decide), rat_div_pos_of_nat 128940349 100000000 (by decide) (by decide), rat_div_pos_of_nat 44977481 50000000 (by decide) (by decide), rat_div_pos_of_nat 739999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 2854046227 2000000000 256089 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256089 256000 1024 14275192271 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3632226887 10000000000 24975263 25000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 24975263 25000000 1024 453579109 1250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((179755303 : Rat) / (156250000 : Rat)) + ((7687609 : Rat) / (10000000000 : Rat)) * ((89 : Rat) / (250 : Rat)) = (2876769045201 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 13400407503740752256981544592202272328928186902984923251231543494826649 50000000 2876769045201 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11507076181 10000000000 1023 37265161093398248281798681862895587925135338510653883749936055875481 160000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 28767687 25000000 1 11507074829 10000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 44977481 50000000 4999483127 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1031 2000 1 1031 2000 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((37 : Rat) / (50 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (260001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 260001 1000000 30 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((1031 : Rat) / (2000 : Rat)) + (1 : Rat) / 1000000000000000) * ((128940349 : Rat) / (100000000 : Rat)) = (66468749909500128940349 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((739999 : Rat) / (1000000 : Rat)) * ((44977481 : Rat) / (50000000 : Rat)) = (33283290962519 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 66468749909500128940349 100000000000000000000000 1 33283290962519 50000000000000 1 (by decide) (by decide) (by decide))

def sec8_end_cert_8 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((507 : Rat) / (1000 : Rat))
  wn := 5
  wd := 4
  km := 200000
  m0 := 1024
  p0 := 31
  eta0 := ((201 : Rat) / (500 : Rat))
  s1 := ((512201 : Rat) / (512000 : Rat))
  s2 := ((99893859 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((1867633577 : Rat) / (1250000000 : Rat))
  s1_m_hi := ((7473467077 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((210893351 : Rat) / (625000000 : Rat))
  s2_m_hi := ((842678027 : Rat) / (2500000000 : Rat))
  N0_hi := ((5910671313 : Rat) / (5000000000 : Rat))
  C_c := ((11818027799 : Rat) / (10000000000 : Rat))
  C_s := ((4122917 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((12875918695938995671451950901342906675984099590544094028665098428259556055520557291 : Rat) / (50000000 : Rat))
  n_pow_hi := ((680756039895946585689334450026247526878126470378872082117162062341860821018656571 : Rat) / (3125000 : Rat))
  phi0_lo := ((1182133967 : Rat) / (1000000000 : Rat))
  r0 := ((28580733 : Rat) / (25000000 : Rat))
  c1 := ((33676861 : Rat) / (100000000 : Rat))
  k0 := ((101124841 : Rat) / (100000000 : Rat))
  val_u := ((312470051 : Rat) / (312500000 : Rat))
  one_plus_u := ((123597743 : Rat) / (100000000 : Rat))
  rho_mid := ((45326027 : Rat) / (50000000 : Rat))
  r_lam := ((58077293253897 : Rat) / (100000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 201 500 (by decide) (by decide), rat_div_pos_of_nat 512201 512000 (by decide) (by decide), rat_div_pos_of_nat 99893859 100000000 (by decide) (by decide), rat_div_pos_of_nat 1867633577 1250000000 (by decide) (by decide), rat_div_pos_of_nat 210893351 625000000 (by decide) (by decide), rat_div_pos_of_nat 5910671313 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11818027799 10000000000 (by decide) (by decide), rat_div_pos_of_nat 4122917 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1182133967 1000000000 (by decide) (by decide), rat_div_pos_of_nat 28580733 25000000 (by decide) (by decide), rat_div_pos_of_nat 33676861 100000000 (by decide) (by decide), rat_div_pos_of_nat 101124841 100000000 (by decide) (by decide), rat_div_pos_of_nat 312470051 312500000 (by decide) (by decide), rat_div_pos_of_nat 123597743 100000000 (by decide) (by decide), rat_div_pos_of_nat 45326027 50000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 1867633577 1250000000 512201 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512201 512000 1024 7473467077 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 210893351 625000000 99893859 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99893859 100000000 1024 842678027 2500000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((11818027799 : Rat) / (10000000000 : Rat)) + ((4122917 : Rat) / (5000000000 : Rat)) * ((201 : Rat) / (500 : Rat)) = (2955335656067 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 12875918695938995671451950901342906675984099590544094028665098428259556055520557291 50000000 2955335656067 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5910671313 5000000000 1023 680756039895946585689334450026247526878126470378872082117162062341860821018656571 3125000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 28580733 25000000 5 1182133967 1000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 45326027 50000000 312470051 312500000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 507 1000 4 58077293253897 100000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((58077293253897 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((123597743 : Rat) / (100000000 : Rat)) = (71782223657308075142453 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((45326027 : Rat) / (50000000 : Rat)) = (33087954383973 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 71782223657308075142453 100000000000000000000000 5 33087954383973 50000000000000 4 (by decide) (by decide) (by decide))

def sec8_dense_cert_2 : KappaCert where
  p := ((37 : Rat) / (50 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((5149 : Rat) / (10000 : Rat))
  wn := 5
  wd := 4
  km := 200000
  m0 := 1024
  p0 := 30
  eta0 := ((391 : Rat) / (1000 : Rat))
  s1 := ((1024391 : Rat) / (1024000 : Rat))
  s2 := ((24972831 : Rat) / (25000000 : Rat))
  s1_m1_lo := ((3694459773 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((14783481803 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((3287821111 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((82106201 : Rat) / (250000000 : Rat))
  N0_hi := ((5896834763 : Rat) / (5000000000 : Rat))
  C_c := ((5895211463 : Rat) / (5000000000 : Rat))
  C_s := ((4151661 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((2336301952318306028140770903783213382174457340648711806495333941930860963474666847 : Rat) / (100000000 : Rat))
  n_pow_hi := ((99048992762583944672757570227070613356658448905643565071453423716070336369087979 : Rat) / (5000000 : Rat))
  phi0_lo := ((5896833611 : Rat) / (5000000000 : Rat))
  r0 := ((28527197 : Rat) / (25000000 : Rat))
  c1 := ((16714013 : Rat) / (50000000 : Rat))
  k0 := ((100855221 : Rat) / (100000000 : Rat))
  val_u := ((2499773081 : Rat) / (2500000000 : Rat))
  one_plus_u := ((12392879 : Rat) / (10000000 : Rat))
  rho_mid := ((22780971 : Rat) / (25000000 : Rat))
  r_lam := ((29400066842137 : Rat) / (50000000000000 : Rat))
  p_star_short := ((739999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 391 1000 (by decide) (by decide), rat_div_pos_of_nat 1024391 1024000 (by decide) (by decide), rat_div_pos_of_nat 24972831 25000000 (by decide) (by decide), rat_div_pos_of_nat 3694459773 2500000000 (by decide) (by decide), rat_div_pos_of_nat 3287821111 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5896834763 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5895211463 5000000000 (by decide) (by decide), rat_div_pos_of_nat 4151661 5000000000 (by decide) (by decide), rat_div_pos_of_nat 5896833611 5000000000 (by decide) (by decide), rat_div_pos_of_nat 28527197 25000000 (by decide) (by decide), rat_div_pos_of_nat 16714013 50000000 (by decide) (by decide), rat_div_pos_of_nat 100855221 100000000 (by decide) (by decide), rat_div_pos_of_nat 2499773081 2500000000 (by decide) (by decide), rat_div_pos_of_nat 12392879 10000000 (by decide) (by decide), rat_div_pos_of_nat 22780971 25000000 (by decide) (by decide), rat_div_pos_of_nat 739999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3694459773 2500000000 1024391 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024391 1024000 1024 14783481803 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3287821111 10000000000 24972831 25000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 24972831 25000000 1024 82106201 250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5895211463 : Rat) / (5000000000 : Rat)) + ((4151661 : Rat) / (5000000000 : Rat)) * ((391 : Rat) / (1000 : Rat)) = (5896834762451 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 2336301952318306028140770903783213382174457340648711806495333941930860963474666847 100000000 5896834762451 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5896834763 5000000000 1023 99048992762583944672757570227070613356658448905643565071453423716070336369087979 5000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 28527197 25000000 5 5896833611 5000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 22780971 25000000 2499773081 2500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 5149 10000 4 29400066842137 50000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((37 : Rat) / (50 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (260001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 260001 1000000 30 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((29400066842137 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((12392879 : Rat) / (10000000 : Rat)) = (7287029419330331241339 : Rat) / (10000000000000000000000 : Rat) := by grind only
    have heqR : ((739999 : Rat) / (1000000 : Rat)) * ((22780971 : Rat) / (25000000 : Rat)) = (16857895759029 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 7287029419330331241339 10000000000000000000000 5 16857895759029 25000000000000 4 (by decide) (by decide) (by decide))

def sec8_dense_cert_3 : KappaCert where
  p := ((19 : Rat) / (25 : Rat))
  mu := ((13 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 1
  wd := 1
  km := 1000000
  m0 := 1024
  p0 := 29
  eta0 := ((67 : Rat) / (200 : Rat))
  s1 := ((204867 : Rat) / (204800 : Rat))
  s2 := ((99896403 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((13974066411 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((6989319003 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((3463357327 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((1729884697 : Rat) / (5000000000 : Rat))
  N0_hi := ((11454099021 : Rat) / (10000000000 : Rat))
  C_c := ((286287143 : Rat) / (250000000 : Rat))
  C_s := ((3900453 : Rat) / (5000000000 : Rat))
  z_pow_lo := ((29710214715013305182283952109737229354605728553122922502130348889489 : Rat) / (12500000 : Rat))
  n_pow_hi := ((20750795322251849968762019732856435834894022785385650214826917171851 : Rat) / (10000000 : Rat))
  phi0_lo := ((2290820089 : Rat) / (2000000000 : Rat))
  r0 := ((28635251 : Rat) / (25000000 : Rat))
  c1 := ((32548299 : Rat) / (100000000 : Rat))
  k0 := ((19335183 : Rat) / (25000000 : Rat))
  val_u := ((999903333 : Rat) / (1000000000 : Rat))
  one_plus_u := ((32321369 : Rat) / (25000000 : Rat))
  rho_mid := ((45287507 : Rat) / (50000000 : Rat))
  r_lam := ((66 : Rat) / (125 : Rat))
  p_star_short := ((759999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 67 200 (by decide) (by decide), rat_div_pos_of_nat 204867 204800 (by decide) (by decide), rat_div_pos_of_nat 99896403 100000000 (by decide) (by decide), rat_div_pos_of_nat 13974066411 10000000000 (by decide) (by decide), rat_div_pos_of_nat 3463357327 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11454099021 10000000000 (by decide) (by decide), rat_div_pos_of_nat 286287143 250000000 (by decide) (by decide), rat_div_pos_of_nat 3900453 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2290820089 2000000000 (by decide) (by decide), rat_div_pos_of_nat 28635251 25000000 (by decide) (by decide), rat_div_pos_of_nat 32548299 100000000 (by decide) (by decide), rat_div_pos_of_nat 19335183 25000000 (by decide) (by decide), rat_div_pos_of_nat 999903333 1000000000 (by decide) (by decide), rat_div_pos_of_nat 32321369 25000000 (by decide) (by decide), rat_div_pos_of_nat 45287507 50000000 (by decide) (by decide), rat_div_pos_of_nat 759999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 13974066411 10000000000 204867 204800 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204867 204800 1024 6989319003 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 3463357327 10000000000 99896403 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99896403 100000000 1024 1729884697 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((286287143 : Rat) / (250000000 : Rat)) + ((3900453 : Rat) / (5000000000 : Rat)) * ((67 : Rat) / (200 : Rat)) = (1145409902351 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 29710214715013305182283952109737229354605728553122922502130348889489 12500000 1145409902351 1000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11454099021 10000000000 1023 20750795322251849968762019732856435834894022785385650214826917171851 10000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 28635251 25000000 1 2290820089 2000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 45287507 50000000 999903333 1000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 1 66 125 1 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((19 : Rat) / (25 : Rat)) - 1 / (((1000000 * 1 : Nat) : Rat))) = (240001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 240001 1000000 29 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((66 : Rat) / (125 : Rat)) + (1 : Rat) / 1000000000000000) * ((32321369 : Rat) / (25000000 : Rat)) = (17065682832000032321369 : Rat) / (25000000000000000000000 : Rat) := by grind only
    have heqR : ((759999 : Rat) / (1000000 : Rat)) * ((45287507 : Rat) / (50000000 : Rat)) = (34418460032493 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 17065682832000032321369 25000000000000000000000 1 34418460032493 50000000000000 1 (by decide) (by decide) (by decide))

def sec8_dense_cert_4 : KappaCert where
  p := ((19 : Rat) / (25 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 5
  wd := 4
  km := 200000
  m0 := 1024
  p0 := 29
  eta0 := ((367 : Rat) / (1000 : Rat))
  s1 := ((1024367 : Rat) / (1024000 : Rat))
  s2 := ((99886507 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((721392963 : Rat) / (500000000 : Rat))
  s1_m_hi := ((14433030183 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((12224843 : Rat) / (39062500 : Rat))
  s2_m_hi := ((3126007977 : Rat) / (10000000000 : Rat))
  N0_hi := ((11719333547 : Rat) / (10000000000 : Rat))
  C_c := ((11716256093 : Rat) / (10000000000 : Rat))
  C_s := ((1677089 : Rat) / (2000000000 : Rat))
  z_pow_lo := ((720468705634334377076420630786169335149506117108924911336293641222227977650773 : Rat) / (20000000 : Rat))
  n_pow_hi := ((12007209322124187408448646623947163371290085451603845024001550634753514350702 : Rat) / (390625 : Rat))
  phi0_lo := ((11719336793 : Rat) / (10000000000 : Rat))
  r0 := ((56766541 : Rat) / (50000000 : Rat))
  c1 := ((16529401 : Rat) / (50000000 : Rat))
  k0 := ((100844273 : Rat) / (100000000 : Rat))
  val_u := ((1249891187 : Rat) / (1250000000 : Rat))
  one_plus_u := ((7746419 : Rat) / (6250000 : Rat))
  rho_mid := ((91471431 : Rat) / (100000000 : Rat))
  r_lam := ((7499238245277 : Rat) / (12500000000000 : Rat))
  p_star_short := ((759999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 367 1000 (by decide) (by decide), rat_div_pos_of_nat 1024367 1024000 (by decide) (by decide), rat_div_pos_of_nat 99886507 100000000 (by decide) (by decide), rat_div_pos_of_nat 721392963 500000000 (by decide) (by decide), rat_div_pos_of_nat 12224843 39062500 (by decide) (by decide), rat_div_pos_of_nat 11719333547 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11716256093 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1677089 2000000000 (by decide) (by decide), rat_div_pos_of_nat 11719336793 10000000000 (by decide) (by decide), rat_div_pos_of_nat 56766541 50000000 (by decide) (by decide), rat_div_pos_of_nat 16529401 50000000 (by decide) (by decide), rat_div_pos_of_nat 100844273 100000000 (by decide) (by decide), rat_div_pos_of_nat 1249891187 1250000000 (by decide) (by decide), rat_div_pos_of_nat 7746419 6250000 (by decide) (by decide), rat_div_pos_of_nat 91471431 100000000 (by decide) (by decide), rat_div_pos_of_nat 759999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 721392963 500000000 1024367 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024367 1024000 1024 14433030183 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 12224843 39062500 99886507 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99886507 100000000 1024 3126007977 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((11716256093 : Rat) / (10000000000 : Rat)) + ((1677089 : Rat) / (2000000000 : Rat)) * ((367 : Rat) / (1000 : Rat)) = (2343866710263 : Rat) / (2000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 720468705634334377076420630786169335149506117108924911336293641222227977650773 20000000 2343866710263 2000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11719333547 10000000000 1023 12007209322124187408448646623947163371290085451603845024001550634753514350702 390625 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 56766541 50000000 5 11719336793 10000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 91471431 100000000 1249891187 1250000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 4 7499238245277 12500000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((19 : Rat) / (25 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (240001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 240001 1000000 29 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((7499238245277 : Rat) / (12500000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((7746419 : Rat) / (6250000 : Rat)) = (4647379330299240791459 : Rat) / (6250000000000000000000 : Rat) := by grind only
    have heqR : ((759999 : Rat) / (1000000 : Rat)) * ((91471431 : Rat) / (100000000 : Rat)) = (69518196088569 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 4647379330299240791459 6250000000000000000000 5 69518196088569 100000000000000 4 (by decide) (by decide) (by decide))

def sec8_dense_cert_5 : KappaCert where
  p := ((39 : Rat) / (50 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((5129 : Rat) / (10000 : Rat))
  wn := 3
  wd := 2
  km := 333334
  m0 := 1024
  p0 := 27
  eta0 := ((91 : Rat) / (250 : Rat))
  s1 := ((256091 : Rat) / (256000 : Rat))
  s2 := ((9987397 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((3596174517 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((14389811379 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((1376216249 : Rat) / (5000000000 : Rat))
  s2_m_hi := ((343620451 : Rat) / (1250000000 : Rat))
  N0_hi := ((11828813229 : Rat) / (10000000000 : Rat))
  C_c := ((1182558801 : Rat) / (1000000000 : Rat))
  C_s := ((8860503 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((983541965156976107284647217815251682549715624416600997108403138630015262633712957 : Rat) / (2000000 : Rat))
  n_pow_hi := ((41573976937027050569491572044047407300296493721601900888636587556337830486406619987 : Rat) / (100000000 : Rat))
  phi0_lo := ((2957204059 : Rat) / (2500000000 : Rat))
  r0 := ((111847819 : Rat) / (100000000 : Rat))
  c1 := ((38465313 : Rat) / (100000000 : Rat))
  k0 := ((60346009 : Rat) / (50000000 : Rat))
  val_u := ((9999104417 : Rat) / (10000000000 : Rat))
  one_plus_u := ((124272151 : Rat) / (100000000 : Rat))
  rho_mid := ((18247361 : Rat) / (20000000 : Rat))
  r_lam := ((64074978044493 : Rat) / (100000000000000 : Rat))
  p_star_short := ((779999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 91 250 (by decide) (by decide), rat_div_pos_of_nat 256091 256000 (by decide) (by decide), rat_div_pos_of_nat 9987397 10000000 (by decide) (by decide), rat_div_pos_of_nat 3596174517 2500000000 (by decide) (by decide), rat_div_pos_of_nat 1376216249 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11828813229 10000000000 (by decide) (by decide), rat_div_pos_of_nat 1182558801 1000000000 (by decide) (by decide), rat_div_pos_of_nat 8860503 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2957204059 2500000000 (by decide) (by decide), rat_div_pos_of_nat 111847819 100000000 (by decide) (by decide), rat_div_pos_of_nat 38465313 100000000 (by decide) (by decide), rat_div_pos_of_nat 60346009 50000000 (by decide) (by decide), rat_div_pos_of_nat 9999104417 10000000000 (by decide) (by decide), rat_div_pos_of_nat 124272151 100000000 (by decide) (by decide), rat_div_pos_of_nat 18247361 20000000 (by decide) (by decide), rat_div_pos_of_nat 779999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3596174517 2500000000 256091 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256091 256000 1024 14389811379 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 1376216249 5000000000 9987397 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9987397 10000000 1024 343620451 1250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((1182558801 : Rat) / (1000000000 : Rat)) + ((8860503 : Rat) / (10000000000 : Rat)) * ((91 : Rat) / (250 : Rat)) = (2957203308273 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 983541965156976107284647217815251682549715624416600997108403138630015262633712957 2000000 2957203308273 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11828813229 10000000000 1023 41573976937027050569491572044047407300296493721601900888636587556337830486406619987 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 111847819 100000000 3 2957204059 2500000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 18247361 20000000 9999104417 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 5129 10000 2 64074978044493 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((39 : Rat) / (50 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (2750018 : Rat) / (12500025 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 2750018 12500025 27 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((64074978044493 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((124272151 : Rat) / (100000000 : Rat)) = (79627353468669312416581 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((779999 : Rat) / (1000000 : Rat)) * ((18247361 : Rat) / (20000000 : Rat)) = (14232923332639 : Rat) / (20000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 79627353468669312416581 100000000000000000000000 3 14232923332639 20000000000000 2 (by decide) (by decide) (by decide))

def sec8_end_cert_9 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((9 : Rat) / (50 : Rat))
  lam := ((1037 : Rat) / (2000 : Rat))
  wn := 3
  wd := 2
  km := 333334
  m0 := 1024
  p0 := 31
  eta0 := ((217 : Rat) / (500 : Rat))
  s1 := ((512217 : Rat) / (512000 : Rat))
  s2 := ((9988541 : Rat) / (10000000 : Rat))
  s1_m1_lo := ((15426231583 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((3086553931 : Rat) / (2000000000 : Rat))
  s2_m1_lo := ((7736489 : Rat) / (25000000 : Rat))
  s2_m_hi := ((96595297 : Rat) / (312500000 : Rat))
  N0_hi := ((12100492873 : Rat) / (10000000000 : Rat))
  C_c := ((2419335507 : Rat) / (2000000000 : Rat))
  C_s := ((1758219 : Rat) / (2000000000 : Rat))
  z_pow_lo := ((77133593057091042026398261191180792408251376571992353813432174328130245940546444516507144541 : Rat) / (12500000 : Rat))
  n_pow_hi := ((6374418955289839062138821992888904221111909623493916451344698238366934435289858745986607681 : Rat) / (1250000 : Rat))
  phi0_lo := ((6050244413 : Rat) / (5000000000 : Rat))
  r0 := ((11355387 : Rat) / (10000000 : Rat))
  c1 := ((15980559 : Rat) / (50000000 : Rat))
  k0 := ((493231 : Rat) / (390625 : Rat))
  val_u := ((124989941 : Rat) / (125000000 : Rat))
  one_plus_u := ((59393099 : Rat) / (50000000 : Rat))
  rho_mid := ((4604487 : Rat) / (5000000 : Rat))
  r_lam := ((32270263490657 : Rat) / (50000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 217 500 (by decide) (by decide), rat_div_pos_of_nat 512217 512000 (by decide) (by decide), rat_div_pos_of_nat 9988541 10000000 (by decide) (by decide), rat_div_pos_of_nat 15426231583 10000000000 (by decide) (by decide), rat_div_pos_of_nat 7736489 25000000 (by decide) (by decide), rat_div_pos_of_nat 12100492873 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2419335507 2000000000 (by decide) (by decide), rat_div_pos_of_nat 1758219 2000000000 (by decide) (by decide), rat_div_pos_of_nat 6050244413 5000000000 (by decide) (by decide), rat_div_pos_of_nat 11355387 10000000 (by decide) (by decide), rat_div_pos_of_nat 15980559 50000000 (by decide) (by decide), rat_div_pos_of_nat 493231 390625 (by decide) (by decide), rat_div_pos_of_nat 124989941 125000000 (by decide) (by decide), rat_div_pos_of_nat 59393099 50000000 (by decide) (by decide), rat_div_pos_of_nat 4604487 5000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 15426231583 10000000000 512217 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512217 512000 1024 3086553931 2000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 7736489 25000000 9988541 10000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 9988541 10000000 1024 96595297 312500000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((2419335507 : Rat) / (2000000000 : Rat)) + ((1758219 : Rat) / (2000000000 : Rat)) * ((217 : Rat) / (500 : Rat)) = (1210049287023 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 77133593057091042026398261191180792408251376571992353813432174328130245940546444516507144541 12500000 1210049287023 1000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 12100492873 10000000000 1023 6374418955289839062138821992888904221111909623493916451344698238366934435289858745986607681 1250000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 11355387 10000000 3 6050244413 5000000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 4604487 5000000 124989941 125000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1037 2000 2 32270263490657 50000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (13500077 : Rat) / (50000100 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 13500077 50000100 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((32270263490657 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((59393099 : Rat) / (50000000 : Rat)) = (38332619085133594913959 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((4604487 : Rat) / (5000000 : Rat)) = (3361270905513 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 38332619085133594913959 50000000000000000000000 3 3361270905513 5000000000000 2 (by decide) (by decide) (by decide))

def sec8_dense_cert_6 : KappaCert where
  p := ((4 : Rat) / (5 : Rat))
  mu := ((13 : Rat) / (50 : Rat))
  lam := ((5221 : Rat) / (10000 : Rat))
  wn := 5
  wd := 4
  km := 200000
  m0 := 1024
  p0 := 26
  eta0 := ((157 : Rat) / (500 : Rat))
  s1 := ((512157 : Rat) / (512000 : Rat))
  s2 := ((3121167 : Rat) / (3125000 : Rat))
  s1_m1_lo := ((13684042413 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((6844119249 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((2849216537 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((2845721803 : Rat) / (10000000000 : Rat))
  N0_hi := ((11519724317 : Rat) / (10000000000 : Rat))
  C_c := ((5758533201 : Rat) / (5000000000 : Rat))
  C_s := ((8464697 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((82545993439570248625558076751621499475670964537612143315623222660116587 : Rat) / (100000000 : Rat))
  n_pow_hi := ((35828111945219679340930326135965039982227038785816470812617563605514529 : Rat) / (50000000 : Rat))
  phi0_lo := ((11519723019 : Rat) / (10000000000 : Rat))
  r0 := ((55991697 : Rat) / (50000000 : Rat))
  c1 := ((482137 : Rat) / (1250000 : Rat))
  k0 := ((12019529 : Rat) / (12500000 : Rat))
  val_u := ((9999048917 : Rat) / (10000000000 : Rat))
  one_plus_u := ((129984411 : Rat) / (100000000 : Rat))
  rho_mid := ((90719711 : Rat) / (100000000 : Rat))
  r_lam := ((29728497411399 : Rat) / (50000000000000 : Rat))
  p_star_short := ((799999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 157 500 (by decide) (by decide), rat_div_pos_of_nat 512157 512000 (by decide) (by decide), rat_div_pos_of_nat 3121167 3125000 (by decide) (by decide), rat_div_pos_of_nat 13684042413 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2849216537 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11519724317 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5758533201 5000000000 (by decide) (by decide), rat_div_pos_of_nat 8464697 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11519723019 10000000000 (by decide) (by decide), rat_div_pos_of_nat 55991697 50000000 (by decide) (by decide), rat_div_pos_of_nat 482137 1250000 (by decide) (by decide), rat_div_pos_of_nat 12019529 12500000 (by decide) (by decide), rat_div_pos_of_nat 9999048917 10000000000 (by decide) (by decide), rat_div_pos_of_nat 129984411 100000000 (by decide) (by decide), rat_div_pos_of_nat 90719711 100000000 (by decide) (by decide), rat_div_pos_of_nat 799999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 13684042413 10000000000 512157 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512157 512000 1024 6844119249 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2849216537 10000000000 3121167 3125000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 3121167 3125000 1024 2845721803 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5758533201 : Rat) / (5000000000 : Rat)) + ((8464697 : Rat) / (10000000000 : Rat)) * ((157 : Rat) / (500 : Rat)) = (5759862158429 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 82545993439570248625558076751621499475670964537612143315623222660116587 100000000 5759862158429 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11519724317 10000000000 1023 35828111945219679340930326135965039982227038785816470812617563605514529 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 55991697 50000000 5 11519723019 10000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 90719711 100000000 9999048917 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 5221 10000 4 29728497411399 50000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((4 : Rat) / (5 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (200001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 200001 1000000 26 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((29728497411399 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((129984411 : Rat) / (100000000 : Rat)) = (77284824518714604004191 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((799999 : Rat) / (1000000 : Rat)) * ((90719711 : Rat) / (100000000 : Rat)) = (72575678080289 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 77284824518714604004191 100000000000000000000000 5 72575678080289 100000000000000 4 (by decide) (by decide) (by decide))

def sec8_dense_cert_7 : KappaCert where
  p := ((4 : Rat) / (5 : Rat))
  mu := ((11 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 3
  wd := 2
  km := 333334
  m0 := 1024
  p0 := 26
  eta0 := ((339 : Rat) / (1000 : Rat))
  s1 := ((1024339 : Rat) / (1024000 : Rat))
  s2 := ((49933789 : Rat) / (50000000 : Rat))
  s1_m1_lo := ((14030001369 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((14034646067 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((515598139 : Rat) / (2000000000 : Rat))
  s2_m_hi := ((2574576869 : Rat) / (10000000000 : Rat))
  N0_hi := ((366956899 : Rat) / (312500000 : Rat))
  C_c := ((5869793891 : Rat) / (5000000000 : Rat))
  C_s := ((1118359 : Rat) / (1250000000 : Rat))
  z_pow_lo := ((220032276006316338912885388099323563022911081621735423040069504240755793957151 : Rat) / (800000 : Rat))
  n_pow_hi := ((11711195648130732489325401024005781097838638402722533041219582961837862279045899 : Rat) / (50000000 : Rat))
  phi0_lo := ((1467827911 : Rat) / (1250000000 : Rat))
  r0 := ((6956489 : Rat) / (6250000 : Rat))
  c1 := ((7600247 : Rat) / (20000000 : Rat))
  k0 := ((7522317 : Rat) / (6250000 : Rat))
  val_u := ((9999182561 : Rat) / (10000000000 : Rat))
  one_plus_u := ((62309483 : Rat) / (50000000 : Rat))
  rho_mid := ((22992467 : Rat) / (25000000 : Rat))
  r_lam := ((32663241808557 : Rat) / (50000000000000 : Rat))
  p_star_short := ((799999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 339 1000 (by decide) (by decide), rat_div_pos_of_nat 1024339 1024000 (by decide) (by decide), rat_div_pos_of_nat 49933789 50000000 (by decide) (by decide), rat_div_pos_of_nat 14030001369 10000000000 (by decide) (by decide), rat_div_pos_of_nat 515598139 2000000000 (by decide) (by decide), rat_div_pos_of_nat 366956899 312500000 (by decide) (by decide), rat_div_pos_of_nat 5869793891 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1118359 1250000000 (by decide) (by decide), rat_div_pos_of_nat 1467827911 1250000000 (by decide) (by decide), rat_div_pos_of_nat 6956489 6250000 (by decide) (by decide), rat_div_pos_of_nat 7600247 20000000 (by decide) (by decide), rat_div_pos_of_nat 7522317 6250000 (by decide) (by decide), rat_div_pos_of_nat 9999182561 10000000000 (by decide) (by decide), rat_div_pos_of_nat 62309483 50000000 (by decide) (by decide), rat_div_pos_of_nat 22992467 25000000 (by decide) (by decide), rat_div_pos_of_nat 799999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 14030001369 10000000000 1024339 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024339 1024000 1024 14034646067 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 515598139 2000000000 49933789 50000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 49933789 50000000 1024 2574576869 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5869793891 : Rat) / (5000000000 : Rat)) + ((1118359 : Rat) / (1250000000 : Rat)) * ((339 : Rat) / (1000 : Rat)) = (1467827596451 : Rat) / (1250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 220032276006316338912885388099323563022911081621735423040069504240755793957151 800000 1467827596451 1250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 366956899 312500000 1023 11711195648130732489325401024005781097838638402722533041219582961837862279045899 50000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 6956489 6250000 3 1467827911 1250000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 22992467 25000000 9999182561 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 2 32663241808557 50000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((4 : Rat) / (5 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (1000007 : Rat) / (5000010 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 1000007 5000010 26 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((32663241808557 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((62309483 : Rat) / (50000000 : Rat)) = (40704594203903495230103 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((799999 : Rat) / (1000000 : Rat)) * ((22992467 : Rat) / (25000000 : Rat)) = (18393950607533 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 40704594203903495230103 50000000000000000000000 3 18393950607533 25000000000000 2 (by decide) (by decide) (by decide))

def sec8_dense_cert_8 : KappaCert where
  p := ((39 : Rat) / (50 : Rat))
  mu := ((13 : Rat) / (50 : Rat))
  lam := ((1267 : Rat) / (2500 : Rat))
  wn := 5
  wd := 4
  km := 200000
  m0 := 1024
  p0 := 27
  eta0 := ((169 : Rat) / (500 : Rat))
  s1 := ((512169 : Rat) / (512000 : Rat))
  s2 := ((24970743 : Rat) / (25000000 : Rat))
  s1_m1_lo := ((2803199339 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((1402062307 : Rat) / (1000000000 : Rat))
  s2_m1_lo := ((603656269 : Rat) / (2000000000 : Rat))
  s2_m_hi := ((376843639 : Rat) / (1250000000 : Rat))
  N0_hi := ((5799659897 : Rat) / (5000000000 : Rat))
  C_c := ((18119513 : Rat) / (15625000 : Rat))
  C_s := ((1675431 : Rat) / (2000000000 : Rat))
  z_pow_lo := ((476291498156711578398497731477388679878670972621550064136758305122927557 : Rat) / (500000 : Rat))
  n_pow_hi := ((82124007618887863127587233674686849555546245729851139883913929468785765713 : Rat) / (100000000 : Rat))
  phi0_lo := ((11599323129 : Rat) / (10000000000 : Rat))
  r0 := ((112602003 : Rat) / (100000000 : Rat))
  c1 := ((2439233 : Rat) / (6250000 : Rat))
  k0 := ((96195359 : Rat) / (100000000 : Rat))
  val_u := ((9999000431 : Rat) / (10000000000 : Rat))
  one_plus_u := ((129930911 : Rat) / (100000000 : Rat))
  rho_mid := ((90270363 : Rat) / (100000000 : Rat))
  r_lam := ((58058964390897 : Rat) / (100000000000000 : Rat))
  p_star_short := ((779999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 169 500 (by decide) (by decide), rat_div_pos_of_nat 512169 512000 (by decide) (by decide), rat_div_pos_of_nat 24970743 25000000 (by decide) (by decide), rat_div_pos_of_nat 2803199339 2000000000 (by decide) (by decide), rat_div_pos_of_nat 603656269 2000000000 (by decide) (by decide), rat_div_pos_of_nat 5799659897 5000000000 (by decide) (by decide), rat_div_pos_of_nat 18119513 15625000 (by decide) (by decide), rat_div_pos_of_nat 1675431 2000000000 (by decide) (by decide), rat_div_pos_of_nat 11599323129 10000000000 (by decide) (by decide), rat_div_pos_of_nat 112602003 100000000 (by decide) (by decide), rat_div_pos_of_nat 2439233 6250000 (by decide) (by decide), rat_div_pos_of_nat 96195359 100000000 (by decide) (by decide), rat_div_pos_of_nat 9999000431 10000000000 (by decide) (by decide), rat_div_pos_of_nat 129930911 100000000 (by decide) (by decide), rat_div_pos_of_nat 90270363 100000000 (by decide) (by decide), rat_div_pos_of_nat 779999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 2803199339 2000000000 512169 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512169 512000 1024 1402062307 1000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 603656269 2000000000 24970743 25000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 24970743 25000000 1024 376843639 1250000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((18119513 : Rat) / (15625000 : Rat)) + ((1675431 : Rat) / (2000000000 : Rat)) * ((169 : Rat) / (500 : Rat)) = (1159931979839 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 476291498156711578398497731477388679878670972621550064136758305122927557 500000 1159931979839 1000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 5799659897 5000000000 1023 82124007618887863127587233674686849555546245729851139883913929468785765713 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 112602003 100000000 5 11599323129 10000000000 4 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 90270363 100000000 9999000431 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1267 2500 4 58058964390897 100000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((39 : Rat) / (50 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (220001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 220001 1000000 27 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((58058964390897 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((129930911 : Rat) / (100000000 : Rat)) = (75436541350258203102581 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((779999 : Rat) / (1000000 : Rat)) * ((90270363 : Rat) / (100000000 : Rat)) = (70410792869637 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 75436541350258203102581 100000000000000000000000 5 70410792869637 100000000000000 4 (by decide) (by decide) (by decide))

def sec8_dense_cert_9 : KappaCert where
  p := ((4 : Rat) / (5 : Rat))
  mu := ((9 : Rat) / (50 : Rat))
  lam := ((519 : Rat) / (1000 : Rat))
  wn := 2
  wd := 1
  km := 500000
  m0 := 1024
  p0 := 26
  eta0 := ((47 : Rat) / (125 : Rat))
  s1 := ((128047 : Rat) / (128000 : Rat))
  s2 := ((31953 : Rat) / (32000 : Rat))
  s1_m1_lo := ((7279060327 : Rat) / (5000000000 : Rat))
  s1_m_hi := ((2912693243 : Rat) / (2000000000 : Rat))
  s2_m1_lo := ((2223203869 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((2219938539 : Rat) / (10000000000 : Rat))
  N0_hi := ((12094748337 : Rat) / (10000000000 : Rat))
  C_c := ((6045562481 : Rat) / (5000000000 : Rat))
  C_s := ((9636641 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((189727507335262909039256621152740338316131031868137847282274615307980455533730447817283293953 : Rat) / (50000000 : Rat))
  n_pow_hi := ((31373530009110343491363215704811528426934399150739513671562174176361679819549715690776970833 : Rat) / (10000000 : Rat))
  phi0_lo := ((12094749191 : Rat) / (10000000000 : Rat))
  r0 := ((10997613 : Rat) / (10000000 : Rat))
  c1 := ((20060663 : Rat) / (50000000 : Rat))
  k0 := ((10463209 : Rat) / (6250000 : Rat))
  val_u := ((2499815737 : Rat) / (2500000000 : Rat))
  one_plus_u := ((119457413 : Rat) / (100000000 : Rat))
  rho_mid := ((46365057 : Rat) / (50000000 : Rat))
  r_lam := ((2251301706791 : Rat) / (3125000000000 : Rat))
  p_star_short := ((799999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 47 125 (by decide) (by decide), rat_div_pos_of_nat 128047 128000 (by decide) (by decide), rat_div_pos_of_nat 31953 32000 (by decide) (by decide), rat_div_pos_of_nat 7279060327 5000000000 (by decide) (by decide), rat_div_pos_of_nat 2223203869 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12094748337 10000000000 (by decide) (by decide), rat_div_pos_of_nat 6045562481 5000000000 (by decide) (by decide), rat_div_pos_of_nat 9636641 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12094749191 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10997613 10000000 (by decide) (by decide), rat_div_pos_of_nat 20060663 50000000 (by decide) (by decide), rat_div_pos_of_nat 10463209 6250000 (by decide) (by decide), rat_div_pos_of_nat 2499815737 2500000000 (by decide) (by decide), rat_div_pos_of_nat 119457413 100000000 (by decide) (by decide), rat_div_pos_of_nat 46365057 50000000 (by decide) (by decide), rat_div_pos_of_nat 799999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 7279060327 5000000000 128047 128000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 128047 128000 1024 2912693243 2000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2223203869 10000000000 31953 32000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 31953 32000 1024 2219938539 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((6045562481 : Rat) / (5000000000 : Rat)) + ((9636641 : Rat) / (10000000000 : Rat)) * ((47 : Rat) / (125 : Rat)) = (1511843542377 : Rat) / (1250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 189727507335262909039256621152740338316131031868137847282274615307980455533730447817283293953 50000000 1511843542377 1250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 12094748337 10000000000 1023 31373530009110343491363215704811528426934399150739513671562174176361679819549715690776970833 10000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 10997613 10000000 2 12094749191 10000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 46365057 50000000 2499815737 2500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 519 1000 1 2251301706791 3125000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((4 : Rat) / (5 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (200001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 200001 1000000 26 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((2251301706791 : Rat) / (3125000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((119457413 : Rat) / (100000000 : Rat)) = (86059096888236084795973 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((799999 : Rat) / (1000000 : Rat)) * ((46365057 : Rat) / (50000000 : Rat)) = (37091999234943 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 86059096888236084795973 100000000000000000000000 2 37091999234943 50000000000000 1 (by decide) (by decide) (by decide))

def sec8_dense_cert_10 : KappaCert where
  p := ((39 : Rat) / (50 : Rat))
  mu := ((9 : Rat) / (50 : Rat))
  lam := ((1261 : Rat) / (2500 : Rat))
  wn := 2
  wd := 1
  km := 500000
  m0 := 1024
  p0 := 27
  eta0 := ((81 : Rat) / (200 : Rat))
  s1 := ((204881 : Rat) / (204800 : Rat))
  s2 := ((3994391 : Rat) / (4000000 : Rat))
  s1_m1_lo := ((14985897529 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((14991824569 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((475988647 : Rat) / (2000000000 : Rat))
  s2_m_hi := ((2376605961 : Rat) / (10000000000 : Rat))
  N0_hi := ((12216463861 : Rat) / (10000000000 : Rat))
  C_c := ((6106287489 : Rat) / (5000000000 : Rat))
  C_s := ((9602179 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((1076978221280322261675507038606402477019124494353651316065756505835406153900439664304878679736469 : Rat) / (10000000 : Rat))
  n_pow_hi := ((8815793826450172094422185907584017187128512605137080222281894093423321772722850398383316388947137 : Rat) / (100000000 : Rat))
  phi0_lo := ((6108231061 : Rat) / (5000000000 : Rat))
  r0 := ((22105621 : Rat) / (20000000 : Rat))
  c1 := ((20233711 : Rat) / (50000000 : Rat))
  k0 := ((16752077 : Rat) / (10000000 : Rat))
  val_u := ((1249902297 : Rat) / (1250000000 : Rat))
  one_plus_u := ((2387577 : Rat) / (2000000 : Rat))
  rho_mid := ((9230781 : Rat) / (10000000 : Rat))
  r_lam := ((71021123618259 : Rat) / (100000000000000 : Rat))
  p_star_short := ((779999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 81 200 (by decide) (by decide), rat_div_pos_of_nat 204881 204800 (by decide) (by decide), rat_div_pos_of_nat 3994391 4000000 (by decide) (by decide), rat_div_pos_of_nat 14985897529 10000000000 (by decide) (by decide), rat_div_pos_of_nat 475988647 2000000000 (by decide) (by decide), rat_div_pos_of_nat 12216463861 10000000000 (by decide) (by decide), rat_div_pos_of_nat 6106287489 5000000000 (by decide) (by decide), rat_div_pos_of_nat 9602179 10000000000 (by decide) (by decide), rat_div_pos_of_nat 6108231061 5000000000 (by decide) (by decide), rat_div_pos_of_nat 22105621 20000000 (by decide) (by decide), rat_div_pos_of_nat 20233711 50000000 (by decide) (by decide), rat_div_pos_of_nat 16752077 10000000 (by decide) (by decide), rat_div_pos_of_nat 1249902297 1250000000 (by decide) (by decide), rat_div_pos_of_nat 2387577 2000000 (by decide) (by decide), rat_div_pos_of_nat 9230781 10000000 (by decide) (by decide), rat_div_pos_of_nat 779999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 14985897529 10000000000 204881 204800 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 204881 204800 1024 14991824569 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 475988647 2000000000 3994391 4000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 3994391 4000000 1024 2376605961 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((6106287489 : Rat) / (5000000000 : Rat)) + ((9602179 : Rat) / (10000000000 : Rat)) * ((81 : Rat) / (200 : Rat)) = (2443292772099 : Rat) / (2000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1076978221280322261675507038606402477019124494353651316065756505835406153900439664304878679736469 10000000 2443292772099 2000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 12216463861 10000000000 1023 8815793826450172094422185907584017187128512605137080222281894093423321772722850398383316388947137 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 22105621 20000000 2 6108231061 5000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 9230781 10000000 1249902297 1250000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1261 2500 1 71021123618259 100000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((39 : Rat) / (50 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (220001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 220001 1000000 27 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((71021123618259 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((2387577 : Rat) / (2000000 : Rat)) = (1695684012651122072007 : Rat) / (2000000000000000000000 : Rat) := by grind only
    have heqR : ((779999 : Rat) / (1000000 : Rat)) * ((9230781 : Rat) / (10000000 : Rat)) = (7199999949219 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 1695684012651122072007 2000000000000000000000 2 7199999949219 10000000000000 1 (by decide) (by decide) (by decide))

def sec8_end_cert_10 : KappaCert where
  p := ((73 : Rat) / (100 : Rat))
  mu := ((7 : Rat) / (50 : Rat))
  lam := ((521 : Rat) / (1000 : Rat))
  wn := 2
  wd := 1
  km := 500000
  m0 := 1024
  p0 := 31
  eta0 := ((241 : Rat) / (500 : Rat))
  s1 := ((512241 : Rat) / (512000 : Rat))
  s2 := ((3121023 : Rat) / (3125000 : Rat))
  s1_m1_lo := ((3236728781 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((8095630799 : Rat) / (5000000000 : Rat))
  s2_m1_lo := ((2717861173 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((542880463 : Rat) / (2000000000 : Rat))
  N0_hi := ((2510499223 : Rat) / (2000000000 : Rat))
  C_c := ((12547869101 : Rat) / (10000000000 : Rat))
  C_s := ((9599617 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((6289092481079618074411139210722263755871802001606557090146160889401892148409672992948107466377100786560424199 : Rat) / (50000000 : Rat))
  n_pow_hi := ((2505115997755879452973236054720486001649286917233440724818889018608037923761127928068944567992686655743196559 : Rat) / (25000000 : Rat))
  phi0_lo := ((12552496287 : Rat) / (10000000000 : Rat))
  r0 := ((112037923 : Rat) / (100000000 : Rat))
  c1 := ((31913117 : Rat) / (100000000 : Rat))
  k0 := ((8763913 : Rat) / (5000000 : Rat))
  val_u := ((4999648171 : Rat) / (5000000000 : Rat))
  one_plus_u := ((114096253 : Rat) / (100000000 : Rat))
  rho_mid := ((3721911 : Rat) / (4000000 : Rat))
  r_lam := ((2887213189219 : Rat) / (4000000000000 : Rat))
  p_star_short := ((729999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 241 500 (by decide) (by decide), rat_div_pos_of_nat 512241 512000 (by decide) (by decide), rat_div_pos_of_nat 3121023 3125000 (by decide) (by decide), rat_div_pos_of_nat 3236728781 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2717861173 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2510499223 2000000000 (by decide) (by decide), rat_div_pos_of_nat 12547869101 10000000000 (by decide) (by decide), rat_div_pos_of_nat 9599617 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12552496287 10000000000 (by decide) (by decide), rat_div_pos_of_nat 112037923 100000000 (by decide) (by decide), rat_div_pos_of_nat 31913117 100000000 (by decide) (by decide), rat_div_pos_of_nat 8763913 5000000 (by decide) (by decide), rat_div_pos_of_nat 4999648171 5000000000 (by decide) (by decide), rat_div_pos_of_nat 114096253 100000000 (by decide) (by decide), rat_div_pos_of_nat 3721911 4000000 (by decide) (by decide), rat_div_pos_of_nat 729999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3236728781 2000000000 512241 512000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 512241 512000 1024 8095630799 5000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2717861173 10000000000 3121023 3125000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 3121023 3125000 1024 542880463 2000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((12547869101 : Rat) / (10000000000 : Rat)) + ((9599617 : Rat) / (10000000000 : Rat)) * ((241 : Rat) / (500 : Rat)) = (6276248058197 : Rat) / (5000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 6289092481079618074411139210722263755871802001606557090146160889401892148409672992948107466377100786560424199 50000000 6276248058197 5000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 2510499223 2000000000 1023 2505115997755879452973236054720486001649286917233440724818889018608037923761127928068944567992686655743196559 25000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 112037923 100000000 2 12552496287 10000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 3721911 4000000 4999648171 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 521 1000 1 2887213189219 4000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((73 : Rat) / (100 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (270001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 270001 1000000 31 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((2887213189219 : Rat) / (4000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((114096253 : Rat) / (100000000 : Rat)) = (82355051625517088198003 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((729999 : Rat) / (1000000 : Rat)) * ((3721911 : Rat) / (4000000 : Rat)) = (2716991308089 : Rat) / (4000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 82355051625517088198003 100000000000000000000000 2 2716991308089 4000000000000 1 (by decide) (by decide) (by decide))

def sec8_dense_cert_11 : KappaCert where
  p := ((39 : Rat) / (50 : Rat))
  mu := ((7 : Rat) / (50 : Rat))
  lam := ((1297 : Rat) / (2500 : Rat))
  wn := 5
  wd := 2
  km := 200000
  m0 := 1024
  p0 := 27
  eta0 := ((439 : Rat) / (1000 : Rat))
  s1 := ((1024439 : Rat) / (1024000 : Rat))
  s2 := ((99848003 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((15503447193 : Rat) / (10000000000 : Rat))
  s1_m_hi := ((15510093691 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((263693277 : Rat) / (1250000000 : Rat))
  s2_m_hi := ((210633977 : Rat) / (1000000000 : Rat))
  N0_hi := ((502450177 : Rat) / (400000000 : Rat))
  C_c := ((392399237 : Rat) / (312500000 : Rat))
  C_s := ((2550593 : Rat) / (2500000000 : Rat))
  z_pow_lo := ((25692391316514888806143409507022083027036521824511472141246766889544145482516788724894352788246170933705964817 : Rat) / (100000000 : Rat))
  n_pow_hi := ((20453682253492055500752637273469556717480627454659771589239790962282520842272675005092652774893492635189374127 : Rat) / (100000000 : Rat))
  phi0_lo := ((3140313371 : Rat) / (2500000000 : Rat))
  r0 := ((27387551 : Rat) / (25000000 : Rat))
  c1 := ((7682751 : Rat) / (20000000 : Rat))
  k0 := ((218274433 : Rat) / (100000000 : Rat))
  val_u := ((4999672629 : Rat) / (5000000000 : Rat))
  one_plus_u := ((114527217 : Rat) / (100000000 : Rat))
  rho_mid := ((23378763 : Rat) / (25000000 : Rat))
  r_lam := ((38456520860073 : Rat) / (50000000000000 : Rat))
  p_star_short := ((779999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 439 1000 (by decide) (by decide), rat_div_pos_of_nat 1024439 1024000 (by decide) (by decide), rat_div_pos_of_nat 99848003 100000000 (by decide) (by decide), rat_div_pos_of_nat 15503447193 10000000000 (by decide) (by decide), rat_div_pos_of_nat 263693277 1250000000 (by decide) (by decide), rat_div_pos_of_nat 502450177 400000000 (by decide) (by decide), rat_div_pos_of_nat 392399237 312500000 (by decide) (by decide), rat_div_pos_of_nat 2550593 2500000000 (by decide) (by decide), rat_div_pos_of_nat 3140313371 2500000000 (by decide) (by decide), rat_div_pos_of_nat 27387551 25000000 (by decide) (by decide), rat_div_pos_of_nat 7682751 20000000 (by decide) (by decide), rat_div_pos_of_nat 218274433 100000000 (by decide) (by decide), rat_div_pos_of_nat 4999672629 5000000000 (by decide) (by decide), rat_div_pos_of_nat 114527217 100000000 (by decide) (by decide), rat_div_pos_of_nat 23378763 25000000 (by decide) (by decide), rat_div_pos_of_nat 779999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 15503447193 10000000000 1024439 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024439 1024000 1024 15510093691 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 263693277 1250000000 99848003 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99848003 100000000 1024 210633977 1000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((392399237 : Rat) / (312500000 : Rat)) + ((2550593 : Rat) / (2500000000 : Rat)) * ((439 : Rat) / (1000 : Rat)) = (3140313606327 : Rat) / (2500000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 25692391316514888806143409507022083027036521824511472141246766889544145482516788724894352788246170933705964817 100000000 3140313606327 2500000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 502450177 400000000 1023 20453682253492055500752637273469556717480627454659771589239790962282520842272675005092652774893492635189374127 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 27387551 25000000 5 3140313371 2500000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 23378763 25000000 4999672629 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 1297 2500 2 38456520860073 50000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((39 : Rat) / (50 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (220001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 220001 1000000 27 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((38456520860073 : Rat) / (50000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((114527217 : Rat) / (100000000 : Rat)) = (88086366192132256664037 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((779999 : Rat) / (1000000 : Rat)) * ((23378763 : Rat) / (25000000 : Rat)) = (18235411761237 : Rat) / (25000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 88086366192132256664037 100000000000000000000000 5 18235411761237 25000000000000 2 (by decide) (by decide) (by decide))

def sec8_dense_cert_12 : KappaCert where
  p := ((19 : Rat) / (25 : Rat))
  mu := ((9 : Rat) / (50 : Rat))
  lam := ((4899 : Rat) / (10000 : Rat))
  wn := 2
  wd := 1
  km := 500000
  m0 := 1024
  p0 := 29
  eta0 := ((433 : Rat) / (1000 : Rat))
  s1 := ((1024433 : Rat) / (1024000 : Rat))
  s2 := ((99866097 : Rat) / (100000000 : Rat))
  s1_m1_lo := ((7705417313 : Rat) / (5000000000 : Rat))
  s1_m_hi := ((15417351123 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((634793901 : Rat) / (2500000000 : Rat))
  s2_m_hi := ((2535775573 : Rat) / (10000000000 : Rat))
  N0_hi := ((1232576011 : Rat) / (1000000000 : Rat))
  C_c := ((12321623589 : Rat) / (10000000000 : Rat))
  C_s := ((9553171 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((98455540926863426568411110554025494770210782003138503541890579103843970154666104531401156567647444773 : Rat) / (100000000 : Rat))
  n_pow_hi := ((15975570404989775038995333557726735128686831593674096147191479084918682079914306958716101465639239299 : Rat) / (20000000 : Rat))
  phi0_lo := ((12325760969 : Rat) / (10000000000 : Rat))
  r0 := ((111021443 : Rat) / (100000000 : Rat))
  c1 := ((10214141 : Rat) / (25000000 : Rat))
  k0 := ((41960229 : Rat) / (25000000 : Rat))
  val_u := ((4999574487 : Rat) / (5000000000 : Rat))
  one_plus_u := ((23830063 : Rat) / (20000000 : Rat))
  rho_mid := ((91654073 : Rat) / (100000000 : Rat))
  r_lam := ((69992856778389 : Rat) / (100000000000000 : Rat))
  p_star_short := ((759999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 433 1000 (by decide) (by decide), rat_div_pos_of_nat 1024433 1024000 (by decide) (by decide), rat_div_pos_of_nat 99866097 100000000 (by decide) (by decide), rat_div_pos_of_nat 7705417313 5000000000 (by decide) (by decide), rat_div_pos_of_nat 634793901 2500000000 (by decide) (by decide), rat_div_pos_of_nat 1232576011 1000000000 (by decide) (by decide), rat_div_pos_of_nat 12321623589 10000000000 (by decide) (by decide), rat_div_pos_of_nat 9553171 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12325760969 10000000000 (by decide) (by decide), rat_div_pos_of_nat 111021443 100000000 (by decide) (by decide), rat_div_pos_of_nat 10214141 25000000 (by decide) (by decide), rat_div_pos_of_nat 41960229 25000000 (by decide) (by decide), rat_div_pos_of_nat 4999574487 5000000000 (by decide) (by decide), rat_div_pos_of_nat 23830063 20000000 (by decide) (by decide), rat_div_pos_of_nat 91654073 100000000 (by decide) (by decide), rat_div_pos_of_nat 759999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 7705417313 5000000000 1024433 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024433 1024000 1024 15417351123 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 634793901 2500000000 99866097 100000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 99866097 100000000 1024 2535775573 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((12321623589 : Rat) / (10000000000 : Rat)) + ((9553171 : Rat) / (10000000000 : Rat)) * ((433 : Rat) / (1000 : Rat)) = (12325760112043 : Rat) / (10000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 98455540926863426568411110554025494770210782003138503541890579103843970154666104531401156567647444773 100000000 12325760112043 10000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 1232576011 1000000000 1023 15975570404989775038995333557726735128686831593674096147191479084918682079914306958716101465639239299 20000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 111021443 100000000 2 12325760969 10000000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 91654073 100000000 4999574487 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 4899 10000 1 69992856778389 100000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((19 : Rat) / (25 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (240001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 240001 1000000 29 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((69992856778389 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((23830063 : Rat) / (20000000 : Rat)) = (16679341865789892915133 : Rat) / (20000000000000000000000 : Rat) := by grind only
    have heqR : ((759999 : Rat) / (1000000 : Rat)) * ((91654073 : Rat) / (100000000 : Rat)) = (69657003825927 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 16679341865789892915133 20000000000000000000000 2 69657003825927 100000000000000 1 (by decide) (by decide) (by decide))

def sec8_dense_cert_13 : KappaCert where
  p := ((19 : Rat) / (25 : Rat))
  mu := ((7 : Rat) / (50 : Rat))
  lam := ((2521 : Rat) / (5000 : Rat))
  wn := 5
  wd := 2
  km := 200000
  m0 := 1024
  p0 := 29
  eta0 := ((47 : Rat) / (100 : Rat))
  s1 := ((102447 : Rat) / (102400 : Rat))
  s2 := ((19970931 : Rat) / (20000000 : Rat))
  s1_m1_lo := ((3198175443 : Rat) / (2000000000 : Rat))
  s1_m_hi := ((15998216779 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((2258326703 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((2255044339 : Rat) / (10000000000 : Rat))
  N0_hi := ((12699841651 : Rat) / (10000000000 : Rat))
  C_c := ((12695051359 : Rat) / (10000000000 : Rat))
  C_s := ((10192113 : Rat) / (10000000000 : Rat))
  z_pow_lo := ((1947445603505259973712917117239883302120030445545180805112027417913710424916867920829015627454270829521891070471571 : Rat) / (100000000 : Rat))
  n_pow_hi := ((1533440717392647496555920377737145870732122406222546225695333332950995182959246341623307630219432748129621301632583 : Rat) / (100000000 : Rat))
  phi0_lo := ((12699841517 : Rat) / (10000000000 : Rat))
  r0 := ((110032079 : Rat) / (100000000 : Rat))
  c1 := ((19353203 : Rat) / (50000000 : Rat))
  k0 := ((218504043 : Rat) / (100000000 : Rat))
  val_u := ((9999294131 : Rat) / (10000000000 : Rat))
  one_plus_u := ((114406283 : Rat) / (100000000 : Rat))
  rho_mid := ((93026709 : Rat) / (100000000 : Rat))
  r_lam := ((15207965974823 : Rat) / (20000000000000 : Rat))
  p_star_short := ((759999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 47 100 (by decide) (by decide), rat_div_pos_of_nat 102447 102400 (by decide) (by decide), rat_div_pos_of_nat 19970931 20000000 (by decide) (by decide), rat_div_pos_of_nat 3198175443 2000000000 (by decide) (by decide), rat_div_pos_of_nat 2258326703 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12699841651 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12695051359 10000000000 (by decide) (by decide), rat_div_pos_of_nat 10192113 10000000000 (by decide) (by decide), rat_div_pos_of_nat 12699841517 10000000000 (by decide) (by decide), rat_div_pos_of_nat 110032079 100000000 (by decide) (by decide), rat_div_pos_of_nat 19353203 50000000 (by decide) (by decide), rat_div_pos_of_nat 218504043 100000000 (by decide) (by decide), rat_div_pos_of_nat 9999294131 10000000000 (by decide) (by decide), rat_div_pos_of_nat 114406283 100000000 (by decide) (by decide), rat_div_pos_of_nat 93026709 100000000 (by decide) (by decide), rat_div_pos_of_nat 759999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3198175443 2000000000 102447 102400 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 102447 102400 1024 15998216779 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 2258326703 10000000000 19970931 20000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 19970931 20000000 1024 2255044339 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((12695051359 : Rat) / (10000000000 : Rat)) + ((10192113 : Rat) / (10000000000 : Rat)) * ((47 : Rat) / (100 : Rat)) = (1269984165211 : Rat) / (1000000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1947445603505259973712917117239883302120030445545180805112027417913710424916867920829015627454270829521891070471571 100000000 1269984165211 1000000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 12699841651 10000000000 1023 1533440717392647496555920377737145870732122406222546225695333332950995182959246341623307630219432748129621301632583 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 110032079 100000000 5 12699841517 10000000000 2 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 93026709 100000000 9999294131 10000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 2521 5000 2 15207965974823 20000000000000 5 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((19 : Rat) / (25 : Rat)) - 1 / (((200000 * 5 : Nat) : Rat))) = (240001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 240001 1000000 29 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((15207965974823 : Rat) / (20000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((114406283 : Rat) / (100000000 : Rat)) = (86994342958498665051733 : Rat) / (100000000000000000000000 : Rat) := by grind only
    have heqR : ((759999 : Rat) / (1000000 : Rat)) * ((93026709 : Rat) / (100000000 : Rat)) = (70700205813291 : Rat) / (100000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 86994342958498665051733 100000000000000000000000 5 70700205813291 100000000000000 2 (by decide) (by decide) (by decide))

def sec8_dense_cert_14 : KappaCert where
  p := ((37 : Rat) / (50 : Rat))
  mu := ((7 : Rat) / (50 : Rat))
  lam := ((66 : Rat) / (125 : Rat))
  wn := 2
  wd := 1
  km := 500000
  m0 := 1024
  p0 := 30
  eta0 := ((117 : Rat) / (250 : Rat))
  s1 := ((256117 : Rat) / (256000 : Rat))
  s2 := ((49934961 : Rat) / (50000000 : Rat))
  s1_m1_lo := ((3989743297 : Rat) / (2500000000 : Rat))
  s1_m_hi := ((15966266939 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((660159747 : Rat) / (2500000000 : Rat))
  s2_m_hi := ((2637204099 : Rat) / (10000000000 : Rat))
  N0_hi := ((1562587159 : Rat) / (1250000000 : Rat))
  C_c := ((12496192977 : Rat) / (10000000000 : Rat))
  C_s := ((2406141 : Rat) / (2500000000 : Rat))
  z_pow_lo := ((182246748977077876798061817974905196827126537258334202020620062360665151420574496185200976700375834303744871 : Rat) / (100000000 : Rat))
  n_pow_hi := ((145789255430615722998554751365339220787786431883639327315560072951536563241480015541975932590575025325002239 : Rat) / (100000000 : Rat))
  phi0_lo := ((3125174249 : Rat) / (2500000000 : Rat))
  r0 := ((22361303 : Rat) / (20000000 : Rat))
  c1 := ((6352931 : Rat) / (20000000 : Rat))
  k0 := ((175113583 : Rat) / (100000000 : Rat))
  val_u := ((4999663491 : Rat) / (5000000000 : Rat))
  one_plus_u := ((1142039 : Rat) / (1000000 : Rat))
  rho_mid := ((46670097 : Rat) / (50000000 : Rat))
  r_lam := ((3633180424917 : Rat) / (5000000000000 : Rat))
  p_star_short := ((739999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 117 250 (by decide) (by decide), rat_div_pos_of_nat 256117 256000 (by decide) (by decide), rat_div_pos_of_nat 49934961 50000000 (by decide) (by decide), rat_div_pos_of_nat 3989743297 2500000000 (by decide) (by decide), rat_div_pos_of_nat 660159747 2500000000 (by decide) (by decide), rat_div_pos_of_nat 1562587159 1250000000 (by decide) (by decide), rat_div_pos_of_nat 12496192977 10000000000 (by decide) (by decide), rat_div_pos_of_nat 2406141 2500000000 (by decide) (by decide), rat_div_pos_of_nat 3125174249 2500000000 (by decide) (by decide), rat_div_pos_of_nat 22361303 20000000 (by decide) (by decide), rat_div_pos_of_nat 6352931 20000000 (by decide) (by decide), rat_div_pos_of_nat 175113583 100000000 (by decide) (by decide), rat_div_pos_of_nat 4999663491 5000000000 (by decide) (by decide), rat_div_pos_of_nat 1142039 1000000 (by decide) (by decide), rat_div_pos_of_nat 46670097 50000000 (by decide) (by decide), rat_div_pos_of_nat 739999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 3989743297 2500000000 256117 256000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 256117 256000 1024 15966266939 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 660159747 2500000000 49934961 50000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 49934961 50000000 1024 2637204099 10000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((12496192977 : Rat) / (10000000000 : Rat)) + ((2406141 : Rat) / (2500000000 : Rat)) * ((117 : Rat) / (250 : Rat)) = (1562587159119 : Rat) / (1250000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 182246748977077876798061817974905196827126537258334202020620062360665151420574496185200976700375834303744871 100000000 1562587159119 1250000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 1562587159 1250000000 1023 145789255430615722998554751365339220787786431883639327315560072951536563241480015541975932590575025325002239 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 22361303 20000000 2 3125174249 2500000000 1 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 46670097 50000000 4999663491 5000000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 66 125 1 3633180424917 5000000000000 2 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((37 : Rat) / (50 : Rat)) - 1 / (((500000 * 2 : Nat) : Rat))) = (260001 : Rat) / (1000000 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 260001 1000000 30 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((3633180424917 : Rat) / (5000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((1142039 : Rat) / (1000000 : Rat)) = (829846747858358294639 : Rat) / (1000000000000000000000 : Rat) := by grind only
    have heqR : ((739999 : Rat) / (1000000 : Rat)) * ((46670097 : Rat) / (50000000 : Rat)) = (34535825109903 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 829846747858358294639 1000000000000000000000 2 34535825109903 50000000000000 1 (by decide) (by decide) (by decide))

def sec8_diag_3499_cert : KappaCert where
  p := ((1 : Rat) / (2 : Rat))
  mu := ((119 : Rat) / (250 : Rat))
  lam := ((539 : Rat) / (2000 : Rat))
  wn := 3
  wd := 5
  km := 333334
  m0 := 1024
  p0 := 54
  eta0 := ((467 : Rat) / (1000 : Rat))
  s1 := ((1024467 : Rat) / (1024000 : Rat))
  s2 := ((49977197 : Rat) / (50000000 : Rat))
  s1_m1_lo := ((1594304503 : Rat) / (1000000000 : Rat))
  s1_m_hi := ((15950315931 : Rat) / (10000000000 : Rat))
  s2_m1_lo := ((6270958999 : Rat) / (10000000000 : Rat))
  s2_m_hi := ((3134049533 : Rat) / (5000000000 : Rat))
  N0_hi := ((11109197817 : Rat) / (10000000000 : Rat))
  C_c := ((5553496171 : Rat) / (5000000000 : Rat))
  C_s := ((4612 : Rat) / (9765625 : Rat))
  z_pow_lo := ((1202584926678923130565877385331030429169280092997912193 : Rat) / (20000000 : Rat))
  n_pow_hi := ((5412554068679333636539544699781640349801239921269999503 : Rat) / (100000000 : Rat))
  phi0_lo := ((11109217489 : Rat) / (10000000000 : Rat))
  r0 := ((23832473 : Rat) / (20000000 : Rat))
  c1 := ((11011401 : Rat) / (20000000 : Rat))
  k0 := ((36073307 : Rat) / (100000000 : Rat))
  val_u := ((2499239537 : Rat) / (2500000000 : Rat))
  one_plus_u := ((83138689 : Rat) / (50000000 : Rat))
  rho_mid := ((36616171 : Rat) / (50000000 : Rat))
  r_lam := ((11244270442689 : Rat) / (100000000000000 : Rat))
  p_star_short := ((499999 : Rat) / (1000000 : Rat))
  h_nat := by decide
  h_param := by grind only
  h_pos := ⟨rat_div_pos_of_nat 467 1000 (by decide) (by decide), rat_div_pos_of_nat 1024467 1024000 (by decide) (by decide), rat_div_pos_of_nat 49977197 50000000 (by decide) (by decide), rat_div_pos_of_nat 1594304503 1000000000 (by decide) (by decide), rat_div_pos_of_nat 6270958999 10000000000 (by decide) (by decide), rat_div_pos_of_nat 11109197817 10000000000 (by decide) (by decide), rat_div_pos_of_nat 5553496171 5000000000 (by decide) (by decide), rat_div_pos_of_nat 4612 9765625 (by decide) (by decide), rat_div_pos_of_nat 11109217489 10000000000 (by decide) (by decide), rat_div_pos_of_nat 23832473 20000000 (by decide) (by decide), rat_div_pos_of_nat 11011401 20000000 (by decide) (by decide), rat_div_pos_of_nat 36073307 100000000 (by decide) (by decide), rat_div_pos_of_nat 2499239537 2500000000 (by decide) (by decide), rat_div_pos_of_nat 83138689 50000000 (by decide) (by decide), rat_div_pos_of_nat 36616171 50000000 (by decide) (by decide), rat_div_pos_of_nat 499999 1000000 (by decide) (by decide)⟩
  h_s1_m1 := rat_div_le_pow_of_nat 1594304503 1000000000 1024467 1024000 1023 (by decide) (by decide) (by decide)
  h_s1_m := rat_div_pow_le_rat_of_nat 1024467 1024000 1024 15950315931 10000000000 (by decide) (by decide) (by decide)
  h_s2_m1 := rat_div_le_pow_of_nat 6270958999 10000000000 49977197 50000000 1023 (by decide) (by decide) (by decide)
  h_s2_m := rat_div_pow_le_rat_of_nat 49977197 50000000 1024 3134049533 5000000000 (by decide) (by decide) (by decide)
  h_N0 := by grind only
  h_Cc := by grind only
  h_Cs := by grind only
  h_zpow := by
    have heqZ : ((5553496171 : Rat) / (5000000000 : Rat)) + ((4612 : Rat) / (9765625 : Rat)) * ((467 : Rat) / (1000 : Rat)) = (694324864831 : Rat) / (625000000000 : Rat) := by grind only
    rw [heqZ]
    exact (rat_div_le_pow_of_nat 1202584926678923130565877385331030429169280092997912193 20000000 694324864831 625000000000 1024 (by decide) (by decide) (by decide))
  h_npow := rat_div_pow_le_rat_of_nat 11109197817 10000000000 1023 5412554068679333636539544699781640349801239921269999503 100000000 (by decide) (by decide) (by decide)
  h_phi0 := by unfold epsBlue; grind only
  h_r0 := rat_div_pow_le_of_nat 23832473 20000000 3 11109217489 10000000000 5 (by decide) (by decide) (by decide)
  h_c1 := by grind only
  h_k0 := by grind only
  h_ared_pos := by grind only
  h_ustar_pos := by grind only
  h_valu := by grind only
  h_oneu := by grind only
  h_rhomid := rat_div_le_pow_of_nat 36616171 50000000 2499239537 2500000000 1024 (by decide) (by decide) (by decide)
  h_pstar_short := by grind only
  h_rlam := rat_div_pow_le_of_nat 539 2000 5 11244270442689 100000000000000 3 (by decide) (by decide) (by decide)
  h_piv := by
    unfold epsPiv
    have heqP : 1 - (((1 : Rat) / (2 : Rat)) - 1 / (((333334 * 3 : Nat) : Rat))) = (250001 : Rat) / (500001 : Rat) := by grind only
    rw [heqP]
    exact (rat_div_pow_le_rat_of_nat 250001 500001 54 1 1000000000000000 (by decide) (by decide) (by decide))
  h_final := by
    unfold epsPiv
    have heqL : (((11244270442689 : Rat) / (100000000000000 : Rat)) + (1 : Rat) / 1000000000000000) * ((83138689 : Rat) / (50000000 : Rat)) = (9348339033666214085899 : Rat) / (50000000000000000000000 : Rat) := by grind only
    have heqR : ((499999 : Rat) / (1000000 : Rat)) * ((36616171 : Rat) / (50000000 : Rat)) = (18308048883829 : Rat) / (50000000000000 : Rat) := by grind only
    rw [heqL, heqR]
    exact (rat_div_pow_lt_of_nat 9348339033666214085899 50000000000000000000000 3 18308048883829 50000000000000 5 (by decide) (by decide) (by decide))

end KimLiuRamsey
