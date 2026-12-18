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
'bindval'('nbCoffre','int'(2),'src_span'(4,1,4,13,64,12)).
'bindval'('clebanque','int'(0),'src_span'(5,1,5,14,77,13)).
'bindval'('COFFRE','setExp'('rangeClosed'('int'(1),'val_of'('nbCoffre','src_span'(6,14,6,22,104,8)))),'src_span'(6,1,6,23,91,22)).
'bindval'('CLE','agent_call'('src_span'(7,7,7,12,120,5),'union',['val_of'('COFFRE','src_span'(7,13,7,19,126,6)),'setExp'('rangeEnum'(['val_of'('clebanque','src_span'(7,21,7,30,134,9))]))]),'src_span'(7,1,7,32,114,31)).
'channel'('inserer','type'('dotTupleType'(['val_of'('COFFRE','src_span'(12,28,12,34,206,6)),'val_of'('CLE','src_span'(12,37,12,40,215,3))]))).
'channel'('enlever','type'('dotTupleType'(['val_of'('COFFRE','src_span'(12,28,12,34,206,6)),'val_of'('CLE','src_span'(12,37,12,40,215,3))]))).
'channel'('ouvrir','type'('dotTupleType'(['val_of'('COFFRE','src_span'(13,27,13,33,245,6))]))).
'channel'('fermer','type'('dotTupleType'(['val_of'('COFFRE','src_span'(13,27,13,33,245,6))]))).
'bindval'('CLEACT','closure'(['inserer','enlever']),'src_span'(17,1,17,32,305,31)).
'bindval'('PORTEACT','closure'(['ouvrir','fermer']),'src_span'(18,1,18,32,337,31)).
'agent'('Cle'(_k),'prefix'('src_span'(23,5,23,12,416,7),['inGuard'(_c,'val_of'('COFFRE','src_span'(23,15,23,21,426,6))),'out'(_k)],'inserer','agent_call'('src_span'(23,27,23,37,438,10),'CleInseree',[_c,_k]),'src_span'(23,24,23,26,434,21)),'src_span'(23,5,23,42,416,37)).
'agent'('CleInseree'(_c2,_k2),'[]'('&'('bool_or'('=='(_k2,'val_of'('clebanque','src_span'(26,15,26,24,488,9))),'=='(_k2,_c2)),'prefix'('src_span'(26,35,26,41,508,6),['out'(_c2)],'ouvrir','agent_call'('src_span'(26,47,26,57,520,10),'CleInseree',[_c2,_k2]),'src_span'(26,44,26,46,516,21))),'prefix'('src_span'(28,9,28,16,552,7),['out'(_c2),'out'(_k2)],'enlever','agent_call'('src_span'(28,24,28,27,567,3),'Cle',[_k2]),'src_span'(28,21,28,23,563,12)),'src_span_operator'('no_loc_info_available','src_span'(27,5,27,7,541,2))),'no_loc_info_available').
'agent'('Coffre'(_c3),'|||'('agent_call'('src_span'(30,13,30,20,587,7),'Serrure',[_c3]),'agent_call'('src_span'(30,28,30,35,602,7),'Serrure',[_c3]),'src_span_operator'('no_loc_info_available','src_span'(30,24,30,27,598,3))),'no_loc_info_available').
'agent'('Serrure'(_c4),'prefix'('src_span'(33,5,33,12,632,7),['out'(_c4),'inGuard'(_k3,'val_of'('CLE','src_span'(33,17,33,20,644,3)))],'inserer','prefix'('src_span'(33,24,33,31,651,7),['out'(_c4),'out'(_k3)],'enlever','agent_call'('src_span'(33,39,33,46,666,7),'Serrure',[_c4]),'src_span'(33,36,33,38,662,16)),'src_span'(33,21,33,23,647,35)),'src_span'(33,5,33,49,632,44)).
'agent'('Porte'(_c5),'prefix'('src_span'(35,12,35,18,689,6),['out'(_c5)],'ouvrir','prefix'('src_span'(35,24,35,30,701,6),['out'(_c5)],'fermer','agent_call'('src_span'(35,36,35,41,713,5),'Porte',[_c5]),'src_span'(35,33,35,35,709,14)),'src_span'(35,21,35,23,697,26)),'src_span'(35,12,35,44,689,32)).
'bindval'('MAIN','sharing'('closure'(['ouvrir']),'sharing'('val_of'('CLEACT','src_span'(47,8,47,14,985,6)),'sharing'('closure'(['ouvrir']),'repInterleave'(['comprehensionGenerator'(_k4,'val_of'('COFFRE','src_span'(43,22,43,28,895,6)))],'agent_call'('src_span'(43,31,43,34,904,3),'Cle',[_k4]),'src_span'(43,18,43,30,891,12)),'agent_call'('src_span'(45,13,45,16,952,3),'Cle',['int'(0)]),'src_span'(44,10,44,28,921,18)),'repInterleave'(['comprehensionGenerator'(_c6,'val_of'('COFFRE','src_span'(48,19,48,25,1013,6)))],'agent_call'('src_span'(48,28,48,34,1022,6),'Coffre',[_c6]),'src_span'(48,15,48,27,1009,12)),'src_span'(47,5,47,17,982,12)),'repInterleave'(['comprehensionGenerator'(_c7,'val_of'('COFFRE','src_span'(51,15,51,21,1073,6)))],'agent_call'('src_span'(51,24,51,29,1082,5),'Porte',[_c7]),'src_span'(51,11,51,23,1069,12)),'src_span'(50,1,50,19,1040,18)),'src_span'(41,1,51,34,855,237)).
'bindval'('PropBankKeyIn','agent_call'('src_span'(53,18,53,21,1111,3),'Cle',['int'(0)]),'src_span'(53,1,53,24,1094,23)).
'bindval'('INSERER','closure'(['inserer']),'src_span'(61,1,61,22,1246,21)).
'bindval'('ENLEVER','closure'(['enlever']),'src_span'(62,1,62,22,1268,21)).
'bindval'('FERMER','closure'(['fermer']),'src_span'(63,1,63,20,1290,19)).
'assertRef'('False','val_of'('PropBankKeyIn','src_span'(65,8,65,21,1318,13)),'Trace','\x5c\'('val_of'('MAIN','src_span'(65,28,65,32,1338,4)),'agent_call'('src_span'(65,35,65,40,1345,5),'union',['val_of'('FERMER','src_span'(65,41,65,47,1351,6)),'agent_call'('src_span'(65,48,65,53,1358,5),'union',['val_of'('INSERER','src_span'(65,54,65,61,1364,7)),'val_of'('ENLEVER','src_span'(65,62,65,69,1372,7))])]),'src_span_operator'('no_loc_info_available','src_span'(65,33,65,34,1343,1))),'src_span'(65,1,65,72,1311,71)).
'comment'('blockComment'('{- Ceci est un commentaire -}'),'src_position'(1,1,0,29)).
'comment'('blockComment'('{- Declaration des constantes -}'),'src_position'(2,1,30,32)).
'comment'('blockComment'('{- Declaration des actions -}'),'src_position'(10,1,148,29)).
'comment'('blockComment'('{- Declaration des ensembles de synchronisation -}'),'src_position'(15,1,253,50)).
'comment'('blockComment'('{- Declaration des processus -}'),'src_position'(20,1,370,31)).
'comment'('blockComment'('{- Declaration du processus principal\xa\   Notons qu\x27\on peut choisir n\x27\importe quel nom,\xa\   car c\x27\est un processus comme un autre -}'),'src_position'(37,1,723,130)).
'comment'('blockComment'('{-\xa\nametype INSERER = {inserer}.COFFRE.COFFRE\xa\nametype ENLEVER = {enlever}.COFFRE.COFFRE\xa\nametype FERMER = {fermer}.COFFRE\xa\-}'),'src_position'(55,1,1119,125)).
'symbol'('nbCoffre','nbCoffre','src_span'(4,1,4,9,64,8),'Ident (Groundrep.)').
'symbol'('clebanque','clebanque','src_span'(5,1,5,10,77,9),'Ident (Groundrep.)').
'symbol'('COFFRE','COFFRE','src_span'(6,1,6,7,91,6),'Ident (Groundrep.)').
'symbol'('CLE','CLE','src_span'(7,1,7,4,114,3),'Ident (Groundrep.)').
'symbol'('union','union','src_span'(7,7,7,12,120,5),'BuiltIn primitive').
'symbol'('inserer','inserer','src_span'(12,9,12,16,187,7),'Channel').
'symbol'('enlever','enlever','src_span'(12,18,12,25,196,7),'Channel').
'symbol'('ouvrir','ouvrir','src_span'(13,9,13,15,227,6),'Channel').
'symbol'('fermer','fermer','src_span'(13,17,13,23,235,6),'Channel').
'symbol'('CLEACT','CLEACT','src_span'(17,1,17,7,305,6),'Ident (Groundrep.)').
'symbol'('PORTEACT','PORTEACT','src_span'(18,1,18,9,337,8),'Ident (Groundrep.)').
'symbol'('Cle','Cle','src_span'(22,1,22,4,403,3),'Funktion or Process').
'symbol'('k','k','src_span'(22,5,22,6,407,1),'Ident (Prolog Variable)').
'symbol'('c','c','src_span'(23,13,23,14,424,1),'Ident (Prolog Variable)').
'symbol'('CleInseree','CleInseree','src_span'(25,1,25,11,455,10),'Funktion or Process').
'symbol'('c2','c','src_span'(25,12,25,13,466,1),'Ident (Prolog Variable)').
'symbol'('k2','k','src_span'(25,14,25,15,468,1),'Ident (Prolog Variable)').
'symbol'('Coffre','Coffre','src_span'(30,1,30,7,575,6),'Funktion or Process').
'symbol'('c3','c','src_span'(30,8,30,9,582,1),'Ident (Prolog Variable)').
'symbol'('Serrure','Serrure','src_span'(32,1,32,8,614,7),'Funktion or Process').
'symbol'('c4','c','src_span'(32,9,32,10,622,1),'Ident (Prolog Variable)').
'symbol'('k3','k','src_span'(33,15,33,16,642,1),'Ident (Prolog Variable)').
'symbol'('Porte','Porte','src_span'(35,1,35,6,678,5),'Funktion or Process').
'symbol'('c5','c','src_span'(35,7,35,8,684,1),'Ident (Prolog Variable)').
'symbol'('MAIN','MAIN','src_span'(41,1,41,5,855,4),'Ident (Groundrep.)').
'symbol'('k4','k','src_span'(43,18,43,19,891,1),'Ident (Prolog Variable)').
'symbol'('c6','c','src_span'(48,15,48,16,1009,1),'Ident (Prolog Variable)').
'symbol'('c7','c','src_span'(51,11,51,12,1069,1),'Ident (Prolog Variable)').
'symbol'('PropBankKeyIn','PropBankKeyIn','src_span'(53,1,53,14,1094,13),'Ident (Groundrep.)').
'symbol'('INSERER','INSERER','src_span'(61,1,61,8,1246,7),'Ident (Groundrep.)').
'symbol'('ENLEVER','ENLEVER','src_span'(62,1,62,8,1268,7),'Ident (Groundrep.)').
'symbol'('FERMER','FERMER','src_span'(63,1,63,7,1290,6),'Ident (Groundrep.)').