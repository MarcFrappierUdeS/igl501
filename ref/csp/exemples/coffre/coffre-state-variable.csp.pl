:- dynamic parserVersionNum/1, parserVersionStr/1, parseResult/5.
:- dynamic module/4.
'parserVersionStr'('0.6.2.1').
'parseResult'('ok','',0,0,0).
:- dynamic channel/2, bindval/3, agent/3.
:- dynamic agent_curry/3, symbol/4.
:- dynamic dataTypeDef/2, subTypeDef/2, nameType/2.
:- dynamic cspTransparent/1.
:- dynamic cspPrint/1.
:- dynamic pragma/1.
:- dynamic comment/2.
:- dynamic assertBool/1, assertRef/5, assertTauPrio/6.
:- dynamic assertModelCheckExt/4, assertModelCheck/3.
:- dynamic assertLtl/4, assertCtl/4.
'parserVersionNum'([0,11,1,1]).
'parserVersionStr'('CSPM-Frontent-0.11.1.1').
'bindval'('nbCoffre','int'(1),'src_span'(4,1,4,13,64,12)).
'bindval'('clebanque','int'(0),'src_span'(5,1,5,14,77,13)).
'bindval'('COFFRE','setExp'('rangeClosed'('int'(1),'val_of'('nbCoffre','src_span'(6,14,6,22,104,8)))),'src_span'(6,1,6,23,91,22)).
'bindval'('CLE','agent_call'('src_span'(7,7,7,12,120,5),'union',['val_of'('COFFRE','src_span'(7,13,7,19,126,6)),'setExp'('rangeEnum'(['val_of'('clebanque','src_span'(7,21,7,30,134,9))]))]),'src_span'(7,1,7,32,114,31)).
'channel'('inserer','type'('dotTupleType'(['val_of'('COFFRE','src_span'(11,28,11,34,205,6)),'val_of'('CLE','src_span'(11,37,11,40,214,3))]))).
'channel'('enlever','type'('dotTupleType'(['val_of'('COFFRE','src_span'(11,28,11,34,205,6)),'val_of'('CLE','src_span'(11,37,11,40,214,3))]))).
'channel'('ouvrir','type'('dotTupleType'(['val_of'('COFFRE','src_span'(12,27,12,33,244,6))]))).
'channel'('fermer','type'('dotTupleType'(['val_of'('COFFRE','src_span'(12,27,12,33,244,6))]))).
'bindval'('SV_CLEACT','closure'(['inserer','enlever']),'src_span'(16,1,16,35,304,34)).
'bindval'('SV_PORTEACT','closure'(['ouvrir']),'src_span'(17,1,17,27,339,26)).
'agent'('SV_Cle'(_k),'prefix'('src_span'(22,5,22,12,416,7),['inGuard'(_c,'val_of'('COFFRE','src_span'(22,15,22,21,426,6))),'out'(_k)],'inserer','prefix'('src_span'(22,27,22,34,438,7),['out'(_c),'out'(_k)],'enlever','agent_call'('src_span'(22,42,22,48,453,6),'SV_Cle',[_k]),'src_span'(22,39,22,41,449,15)),'src_span'(22,24,22,26,434,30)),'src_span'(22,5,22,51,416,46)).
'agent'('SV_Coffre'(_c2),'|||'('agent_call'('src_span'(24,16,24,26,479,10),'SV_Serrure',[_c2]),'agent_call'('src_span'(24,34,24,44,497,10),'SV_Serrure',[_c2]),'src_span_operator'('no_loc_info_available','src_span'(24,30,24,33,493,3))),'no_loc_info_available').
'agent'('SV_Serrure'(_c3),'prefix'('src_span'(27,5,27,12,533,7),['out'(_c3),'inGuard'(_k2,'val_of'('CLE','src_span'(27,17,27,20,545,3)))],'inserer','prefix'('src_span'(27,24,27,31,552,7),['out'(_c3),'out'(_k2)],'enlever','agent_call'('src_span'(27,39,27,49,567,10),'SV_Serrure',[_c3]),'src_span'(27,36,27,38,563,19)),'src_span'(27,21,27,23,548,38)),'src_span'(27,5,27,52,533,47)).
'agent'('SV_Porte'(_c4),'prefix'('src_span'(29,15,29,21,596,6),['out'(_c4)],'ouvrir','prefix'('src_span'(29,27,29,33,608,6),['out'(_c4)],'fermer','agent_call'('src_span'(29,39,29,47,620,8),'SV_Porte',[_c4]),'src_span'(29,36,29,38,616,17)),'src_span'(29,24,29,26,604,29)),'src_span'(29,15,29,50,596,35)).
'agent'('SV_PorteCTRL'(_c5,_s),'[]'('[]'('&'('=='(_s,'setExp'('rangeEnum'(['val_of'('clebanque','src_span'(35,10,35,19,771,9)),_c5]))),'prefix'('src_span'(35,25,35,31,786,6),['out'(_c5)],'ouvrir','agent_call'('src_span'(35,37,35,49,798,12),'SV_PorteCTRL',[_c5,_s]),'src_span'(35,34,35,36,794,23))),'prefix'('src_span'(36,6,36,13,822,7),['out'(_c5),'inGuard'(_k3,'val_of'('CLE','src_span'(36,18,36,21,834,3)))],'inserer','agent_call'('src_span'(36,25,36,37,841,12),'SV_PorteCTRL',[_c5,'agent_call'('src_span'(36,40,36,45,856,5),'union',[_s,'setExp'('rangeEnum'([_k3]))])]),'src_span'(36,22,36,24,837,38)),'src_span_operator'('no_loc_info_available','src_span'(36,1,36,3,817,2))),'prefix'('src_span'(37,6,37,13,876,7),['out'(_c5),'inGuard'(_k4,'val_of'('CLE','src_span'(37,18,37,21,888,3)))],'enlever','agent_call'('src_span'(37,25,37,37,895,12),'SV_PorteCTRL',[_c5,'agent_call'('src_span'(37,40,37,44,910,4),'diff',[_s,'setExp'('rangeEnum'([_k4]))])]),'src_span'(37,22,37,24,891,37)),'src_span_operator'('no_loc_info_available','src_span'(37,1,37,3,871,2))),'no_loc_info_available').
'bindval'('SV_MAIN','sharing'('val_of'('SV_CLEACT','src_span'(44,4,44,13,1042,9)),'sharing'('val_of'('SV_CLEACT','src_span'(41,12,41,21,980,9)),'repInterleave'(['comprehensionGenerator'(_k5,'val_of'('CLE','src_span'(40,17,40,20,951,3)))],'agent_call'('src_span'(40,23,40,29,957,6),'SV_Cle',[_k5]),'src_span'(40,13,40,22,947,9)),'repInterleave'(['comprehensionGenerator'(_c6,'val_of'('COFFRE','src_span'(42,17,42,23,1009,6)))],'agent_call'('src_span'(42,26,42,35,1018,9),'SV_Coffre',[_c6]),'src_span'(42,13,42,25,1005,12)),'src_span'(41,9,41,24,977,15)),'sharing'('val_of'('SV_PORTEACT','src_span'(46,12,46,23,1105,11)),'repInterleave'(['comprehensionGenerator'(_c7,'val_of'('COFFRE','src_span'(45,17,45,23,1071,6)))],'agent_call'('src_span'(45,26,45,34,1080,8),'SV_Porte',[_c7]),'src_span'(45,13,45,25,1067,12)),'repInterleave'(['comprehensionGenerator'(_c8,'val_of'('COFFRE','src_span'(47,17,47,23,1136,6)))],'agent_call'('src_span'(47,26,47,38,1145,12),'SV_PorteCTRL',[_c8,'setExp'('rangeEnum'([]))]),'src_span'(47,13,47,25,1132,12)),'src_span'(46,9,46,26,1102,17)),'src_span'(44,1,44,16,1039,15)),'src_span'(39,1,48,6,925,246)).
'comment'('blockComment'('{- Ceci est un commentaire -}'),'src_position'(1,1,0,29)).
'comment'('blockComment'('{- Declaration des constantes -}'),'src_position'(2,1,30,32)).
'comment'('blockComment'('{- Declaration des actions -}'),'src_position'(9,1,147,29)).
'comment'('blockComment'('{- Declaration des ensembles de synchronisation -}'),'src_position'(14,1,252,50)).
'comment'('blockComment'('{- Declaration des processus -}'),'src_position'(19,1,367,31)).
'comment'('blockComment'('{- Processus qui simule une variable d\x27\etat pour stocker l\x27\ensemble des cles\xa\   inserees dans un coffre -}'),'src_position'(31,1,633,106)).
'symbol'('nbCoffre','nbCoffre','src_span'(4,1,4,9,64,8),'Ident (Groundrep.)').
'symbol'('clebanque','clebanque','src_span'(5,1,5,10,77,9),'Ident (Groundrep.)').
'symbol'('COFFRE','COFFRE','src_span'(6,1,6,7,91,6),'Ident (Groundrep.)').
'symbol'('CLE','CLE','src_span'(7,1,7,4,114,3),'Ident (Groundrep.)').
'symbol'('union','union','src_span'(7,7,7,12,120,5),'BuiltIn primitive').
'symbol'('inserer','inserer','src_span'(11,9,11,16,186,7),'Channel').
'symbol'('enlever','enlever','src_span'(11,18,11,25,195,7),'Channel').
'symbol'('ouvrir','ouvrir','src_span'(12,9,12,15,226,6),'Channel').
'symbol'('fermer','fermer','src_span'(12,17,12,23,234,6),'Channel').
'symbol'('SV_CLEACT','SV_CLEACT','src_span'(16,1,16,10,304,9),'Ident (Groundrep.)').
'symbol'('SV_PORTEACT','SV_PORTEACT','src_span'(17,1,17,12,339,11),'Ident (Groundrep.)').
'symbol'('SV_Cle','SV_Cle','src_span'(21,1,21,7,400,6),'Funktion or Process').
'symbol'('k','k','src_span'(21,8,21,9,407,1),'Ident (Prolog Variable)').
'symbol'('c','c','src_span'(22,13,22,14,424,1),'Ident (Prolog Variable)').
'symbol'('SV_Coffre','SV_Coffre','src_span'(24,1,24,10,464,9),'Funktion or Process').
'symbol'('c2','c','src_span'(24,11,24,12,474,1),'Ident (Prolog Variable)').
'symbol'('SV_Serrure','SV_Serrure','src_span'(26,1,26,11,512,10),'Funktion or Process').
'symbol'('c3','c','src_span'(26,12,26,13,523,1),'Ident (Prolog Variable)').
'symbol'('k2','k','src_span'(27,15,27,16,543,1),'Ident (Prolog Variable)').
'symbol'('SV_Porte','SV_Porte','src_span'(29,1,29,9,582,8),'Funktion or Process').
'symbol'('c4','c','src_span'(29,10,29,11,591,1),'Ident (Prolog Variable)').
'symbol'('SV_PorteCTRL','SV_PorteCTRL','src_span'(34,1,34,13,741,12),'Funktion or Process').
'symbol'('c5','c','src_span'(34,14,34,15,754,1),'Ident (Prolog Variable)').
'symbol'('s','s','src_span'(34,16,34,17,756,1),'Ident (Prolog Variable)').
'symbol'('k3','k','src_span'(36,16,36,17,832,1),'Ident (Prolog Variable)').
'symbol'('k4','k','src_span'(37,16,37,17,886,1),'Ident (Prolog Variable)').
'symbol'('diff','diff','src_span'(37,40,37,44,910,4),'BuiltIn primitive').
'symbol'('SV_MAIN','SV_MAIN','src_span'(39,1,39,8,925,7),'Ident (Groundrep.)').
'symbol'('k5','k','src_span'(40,13,40,14,947,1),'Ident (Prolog Variable)').
'symbol'('c6','c','src_span'(42,13,42,14,1005,1),'Ident (Prolog Variable)').
'symbol'('c7','c','src_span'(45,13,45,14,1067,1),'Ident (Prolog Variable)').
'symbol'('c8','c','src_span'(47,13,47,14,1132,1),'Ident (Prolog Variable)').